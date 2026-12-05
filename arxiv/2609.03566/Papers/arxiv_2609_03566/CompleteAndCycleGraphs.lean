module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imran Anwar, Mughees Ghayas, Azhar Javed,
   "Cohen--Macaulayness of $\mathrm{Inc}(\mathbb{N})$-Invariant Chains of Edge Ideals",
   arXiv:2609.03566, https://arxiv.org/abs/2609.03566. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_03566/README.md.
-/

public import Papers.arxiv_2609_03566.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Dist

/-!
# Complete Graphs and Cyclic Graphs under $\mathrm{Inc}(\mathbb{N})$ for `arXiv:2609.03566`

This module formalizes the complete-graph and cyclic-graph families under the action of
$\mathrm{Inc}(\mathbb{N})$ from *Cohen–Macaulayness of $\mathrm{Inc}(\mathbb{N})$-Invariant
Chains of Edge Ideals* (`arXiv:2609.03566`): the $\mathrm{Inc}(\mathbb{N})$-invariance and
Cohen–Macaulayness of complete graphs $K_n$, the exact adjacency characterization and eventual
completeness of $\mathrm{Inc}(\mathbb{N})_{n,n+r}(I(C_n))$ for cycle graphs $C_n$ ($n \ge 3$,
$r \ge n - 3$), the full Cohen–Macaulayness conjecture for $C_n$ ($n \ge 6$), the antipodal
disconnection phenomenon at $r = n - 4$, the sufficiency of the conjectured range via purity and
complement connectivity, and the concrete $n = 9$ example.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_03566.incGraphAction_completeGraph_eq`,
  `Papers.arxiv_2609_03566.incIdealAction_completeGraph_eq`,
  `Papers.arxiv_2609_03566.isIncInvariantChain_completeGraph`
* `Papers.arxiv_2609_03566.isCohenMacaulay_edgeIdeal_completeGraph`,
  `Papers.arxiv_2609_03566.isCohenMacaulay_incIdealAction_completeGraph`
* `Papers.arxiv_2609_03566.incGraphAction_cycleGraph_adj_iff`,
  `Papers.arxiv_2609_03566.compl_incGraphAction_cycleGraph_adj_iff`
* `Papers.arxiv_2609_03566.incGraphAction_cycleGraph_eq_completeGraph`,
  `Papers.arxiv_2609_03566.incIdealAction_cycleGraph_eq_completeGraph`,
  `Papers.arxiv_2609_03566.isCohenMacaulay_incIdealAction_cycleGraph`
* `Papers.arxiv_2609_03566.cycleIncCohenMacaulayConjecture`,
  `Papers.arxiv_2609_03566.cycleIncCohenMacaulayConjecture_def`,
  `Papers.arxiv_2609_03566.cycleIncCohenMacaulayConjecture_iff`
* `Papers.arxiv_2609_03566.compl_incGraphAction_cycleGraph_antipodal`,
  `Papers.arxiv_2609_03566.not_preconnected_compl_incGraphAction_cycleGraph`,
  `Papers.arxiv_2609_03566.not_isShellable_one_indepComplex_incGraphAction_cycleGraph_antipodal`
* `Papers.arxiv_2609_03566.isPure_one_indepComplex_incGraphAction_cycleGraph`,
  `Papers.arxiv_2609_03566.preconnected_compl_incGraphAction_cycleGraph`,
  `Papers.arxiv_2609_03566.isCohenMacaulay_incIdealAction_cycleGraph_of_ge_half`
* `Papers.arxiv_2609_03566.compl_incGraphAction_cycleGraph_nine_five_adj_iff`,
  `Papers.arxiv_2609_03566.not_preconnected_compl_incGraphAction_cycleGraph_nine_five`,
  `Papers.arxiv_2609_03566.isCohenMacaulay_incIdealAction_cycleGraph_nine`,
  `Papers.arxiv_2609_03566.not_isCohenMacaulay_incIdealAction_cycleGraph_nine_zero`,
  `Papers.arxiv_2609_03566.not_isCohenMacaulay_incIdealAction_cycleGraph_nine_one`

## Source correspondence

* Source: `Paper_II.tex` (`arXiv:2609.03566`), Section 3.3
  (lines 1250–1435).
* Lemma `\label{lem:Kn-generators}` (lines 1264–1287):
  `incGraphAction_completeGraph_eq`, `incIdealAction_completeGraph_eq`,
  `isIncInvariantChain_completeGraph`.
* Lemma `\label{lem:Kn-CM}` (lines 1290–1301):
  `isCohenMacaulay_edgeIdeal_completeGraph`, `isCohenMacaulay_incIdealAction_completeGraph`.
* Lemma `\label{prop:Cn-generators}` (lines 1311–1347):
  `incGraphAction_cycleGraph_adj_iff`, `incGraphAction_cycleGraph_eq_completeGraph`,
  `incIdealAction_cycleGraph_eq_completeGraph`.
* Theorem `\label{Cn-CM}` (lines 1349–1358): `isCohenMacaulay_incIdealAction_cycleGraph`.
* Conjecture `\label{conj:Cn-full-CM}` (lines 1365–1373):
  `cycleIncCohenMacaulayConjecture`, `cycleIncCohenMacaulayConjecture_def`,
  `cycleIncCohenMacaulayConjecture_iff` (with the reverse implication proved in
  `isCohenMacaulay_incIdealAction_cycleGraph_of_ge_half`).
* Structural discussion at $r = n - 4$ (lines 1375–1385):
  `compl_incGraphAction_cycleGraph_adj_iff`, `compl_incGraphAction_cycleGraph_antipodal`,
  `isPure_one_indepComplex_incGraphAction_cycleGraph`,
  `not_preconnected_compl_incGraphAction_cycleGraph`,
  `not_isShellable_one_indepComplex_incGraphAction_cycleGraph_antipodal`.
* Example $n = 9$ (lines 1387–1435):
  `compl_incGraphAction_cycleGraph_nine_five_adj_iff`,
  `not_preconnected_compl_incGraphAction_cycleGraph_nine_five`,
  `isCohenMacaulay_incIdealAction_cycleGraph_nine`,
  `not_isCohenMacaulay_incIdealAction_cycleGraph_nine_zero`,
  `not_isCohenMacaulay_incIdealAction_cycleGraph_nine_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03566

/-! ### 1. Complete Graphs under $\mathrm{Inc}(\mathbb{N})$ -/

section CompleteGraphs

private lemma incGraphAction_completeGraph_adj_of_lt {n : ℕ} (hn : 2 ≤ n) (r : ℕ)
    {u v : Fin (n + r)} (huv : u < v) :
    (incGraphAction n (n + r) (⊤ : SimpleGraph (Fin n))).Adj u v := by
  rw [incGraphAction_adj_iff_exists_edge huv]
  have huv' : u.val < v.val := Fin.lt_def.mp huv
  let p₁ : ℕ := min (n - 2) u.val
  let p₂ : ℕ := min (n - 2 - p₁) (v.val - u.val - 1)
  have hp₁ : p₁ < n := by omega
  have hp₂ : p₁ + p₂ + 1 < n := by omega
  refine ⟨⟨p₁, hp₁⟩, ⟨p₁ + p₂ + 1, hp₂⟩, Fin.lt_def.mpr (by dsimp; omega), ?_, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.top_adj, ne_eq, Fin.ext_iff]; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega

/-- The $\mathrm{Inc}(\mathbb{N})$-action on the complete graph $K_n$ ($n \ge 2$) yields the
complete graph $K_{n+r}$ for every $r \in \mathbb{N}$. -/
theorem incGraphAction_completeGraph_eq {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    incGraphAction n (n + r) (⊤ : SimpleGraph (Fin n)) = (⊤ : SimpleGraph (Fin (n + r))) := by
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · exact SimpleGraph.Adj.ne
  · intro hne
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact incGraphAction_completeGraph_adj_of_lt hn r huv
    · exact (incGraphAction_completeGraph_adj_of_lt hn r hvu).symm

/-- For $n \ge 2$ and every $r \in \mathbb{N}$,
$\mathrm{Inc}(\mathbb{N})_{n,n+r}(I(K_n)) = I(K_{n+r})$. -/
theorem incIdealAction_completeGraph_eq (k : Type*) [CommSemiring k] {n : ℕ} (hn : 2 ≤ n)
    (r : ℕ) :
    incIdealAction k n (n + r) ((⊤ : SimpleGraph (Fin n)).edgeIdeal k) =
      (⊤ : SimpleGraph (Fin (n + r))).edgeIdeal k := by
  rw [incIdealAction_edgeIdeal, incGraphAction_completeGraph_eq hn r]

/-- The edge ideals $(I(K_n))_{n \ge 2}$ form an $\mathrm{Inc}(\mathbb{N})$-invariant chain. -/
theorem isIncInvariantChain_completeGraph (k : Type*) [CommSemiring k] :
    IsIncInvariantChain k 2 (fun n ↦ (⊤ : SimpleGraph (Fin n)).edgeIdeal k) := by
  rw [isIncInvariantChain_iff]
  intro n m hn hnm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact (incIdealAction_completeGraph_eq k hn r).symm

/-- Over any field $k$, the edge ring of the complete graph $K_n$ is Cohen–Macaulay (proved via
$0$-dimensional shellability of the independence complex $\Delta_{K_n}$). -/
theorem isCohenMacaulay_edgeIdeal_completeGraph (k : Type*) [Field k] (n : ℕ) :
    TauCeti.Ring.IsCohenMacaulay ((⊤ : SimpleGraph (Fin n)).EdgeRing k) := by
  have hCM : TauCeti.Ring.IsCohenMacaulay
      ((⊤ : SimpleGraph (Fin n)).indepComplex.StanleyReisnerRing k) :=
    (isShellable_zero_indepComplex_top n).isCohenMacaulay_stanleyReisnerRing k
  exact ((⊤ : SimpleGraph (Fin n)).edgeRingAlgEquivStanleyReisnerRing k).symm.toRingEquiv
    |>.isCohenMacaulay

/-- For every field $k$, $n \ge 2$, and $r \in \mathbb{N}$, the quotient by
$\mathrm{Inc}(\mathbb{N})_{n,n+r}(I(K_n))$ is Cohen–Macaulay. -/
theorem isCohenMacaulay_incIdealAction_completeGraph (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (r : ℕ) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (n + r)) k ⧸
        incIdealAction k n (n + r) ((⊤ : SimpleGraph (Fin n)).edgeIdeal k)) := by
  rw [incIdealAction_completeGraph_eq k hn r]
  exact isCohenMacaulay_edgeIdeal_completeGraph k (n + r)

end CompleteGraphs

/-! ### 2. Cyclic Graphs under $\mathrm{Inc}(\mathbb{N})$ -/

section CycleGraphs

private lemma cycleGraph_adj_iff_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hab' : a.val < b.val := Fin.lt_def.mp hab
  have hba : (b - a).val = b.val - a.val := Fin.sub_val_of_le hab.le
  have hab_sub : (a - b).val = n - b.val + a.val := by
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
  rw [hba, hab_sub]
  omega

/-- Exact adjacency characterization of $\mathrm{Inc}(\mathbb{N})_{n,n+r}(C_n)$ for $n \ge 3$ and
$u < v$: $\{u, v\}$ is an edge if and only if $v - u \le r + 1$ (realized by a consecutive edge
$\{i, i + 1\}$) or $v - u \ge n - 1$ (realized by the wrap edge $\{0, n - 1\}$). -/
theorem incGraphAction_cycleGraph_adj_iff {n : ℕ} (hn : 3 ≤ n) (r : ℕ)
    {u v : Fin (n + r)} (huv : u < v) :
    (incGraphAction n (n + r) (SimpleGraph.cycleGraph n)).Adj u v ↔
      v.val - u.val ≤ r + 1 ∨ n - 1 ≤ v.val - u.val := by
  rw [incGraphAction_adj_iff_exists_edge huv]
  have huv' : u.val < v.val := Fin.lt_def.mp huv
  constructor
  · rintro ⟨a, b, hab, hadj, h1, h2, h3⟩
    rcases (cycleGraph_adj_iff_of_lt hab).mp hadj with hconsec | ⟨ha0, hbn⟩
    · left; omega
    · right; omega
  · rintro (hshort | hlong)
    · let aVal : ℕ := min (n - 2) u.val
      have ha : aVal < n := by omega
      have hb : aVal + 1 < n := by omega
      have hab : (⟨aVal, ha⟩ : Fin n) < ⟨aVal + 1, hb⟩ := Fin.lt_def.mpr (by dsimp; omega)
      refine ⟨⟨aVal, ha⟩, ⟨aVal + 1, hb⟩, hab,
        (cycleGraph_adj_iff_of_lt hab).mpr (Or.inl rfl), ?_, ?_, ?_⟩
      · dsimp; omega
      · dsimp; omega
      · dsimp; omega
    · have h0 : 0 < n := by omega
      have hlast : n - 1 < n := by omega
      have hab : (⟨0, h0⟩ : Fin n) < ⟨n - 1, hlast⟩ := Fin.lt_def.mpr (by dsimp; omega)
      refine ⟨⟨0, h0⟩, ⟨n - 1, hlast⟩, hab,
        (cycleGraph_adj_iff_of_lt hab).mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_, ?_⟩
      · dsimp; omega
      · dsimp; omega
      · dsimp; omega

/-- Complement adjacency characterization for $\mathrm{Inc}(\mathbb{N})_{n,n+r}(C_n)$ ($n \ge 3$):
two vertices $u, v \in \mathrm{Fin}(n + r)$ form a non-edge (independent pair) if and only if
$r + 2 \le |u - v| \le n - 2$. -/
theorem compl_incGraphAction_cycleGraph_adj_iff {n : ℕ} (hn : 3 ≤ n) (r : ℕ)
    (u v : Fin (n + r)) :
    ((incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ).Adj u v ↔
      r + 2 ≤ Nat.dist u.val v.val ∧ Nat.dist u.val v.val ≤ n - 2 := by
  rw [SimpleGraph.compl_adj]
  by_cases heq : u = v
  · subst heq
    simp only [ne_eq, not_true_eq_false, false_and, Nat.dist_self, false_iff]
    omega
  · rcases lt_or_gt_of_ne heq with huv | hvu
    · have hdist : Nat.dist u.val v.val = v.val - u.val := Nat.dist_eq_sub_of_le huv.le
      rw [hdist, incGraphAction_cycleGraph_adj_iff hn r huv]
      simp only [ne_eq, heq, not_false_eq_true, true_and]
      omega
    · have hdist : Nat.dist u.val v.val = u.val - v.val := Nat.dist_eq_sub_of_le_right hvu.le
      rw [hdist, SimpleGraph.adj_comm, incGraphAction_cycleGraph_adj_iff hn r hvu]
      simp only [ne_eq, heq, not_false_eq_true, true_and]
      omega

/-- For $n \ge 3$ and $r \ge n - 3$, the $\mathrm{Inc}(\mathbb{N})$-action on the cycle graph
$C_n$ produces the complete graph $K_{n+r}$. -/
theorem incGraphAction_cycleGraph_eq_completeGraph {n r : ℕ} (hn : 3 ≤ n) (hr : n - 3 ≤ r) :
    incGraphAction n (n + r) (SimpleGraph.cycleGraph n) = (⊤ : SimpleGraph (Fin (n + r))) := by
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · exact SimpleGraph.Adj.ne
  · intro hne
    rcases lt_or_gt_of_ne hne with huv | hvu
    · rw [incGraphAction_cycleGraph_adj_iff hn r huv]
      omega
    · rw [SimpleGraph.adj_comm, incGraphAction_cycleGraph_adj_iff hn r hvu]
      omega

/-- For $n \ge 3$ and $r \ge n - 3$, $\mathrm{Inc}(\mathbb{N})_{n,n+r}(I(C_n)) = I(K_{n+r})$. -/
theorem incIdealAction_cycleGraph_eq_completeGraph (k : Type*) [CommSemiring k]
    {n r : ℕ} (hn : 3 ≤ n) (hr : n - 3 ≤ r) :
    incIdealAction k n (n + r) ((SimpleGraph.cycleGraph n).edgeIdeal k) =
      (⊤ : SimpleGraph (Fin (n + r))).edgeIdeal k := by
  rw [incIdealAction_edgeIdeal, incGraphAction_cycleGraph_eq_completeGraph hn hr]

/-- For every field $k$, $n \ge 3$, and $r \ge n - 3$, the quotient by
$\mathrm{Inc}(\mathbb{N})_{n,n+r}(I(C_n))$ is Cohen–Macaulay. -/
theorem isCohenMacaulay_incIdealAction_cycleGraph (k : Type*) [Field k]
    {n r : ℕ} (hn : 3 ≤ n) (hr : n - 3 ≤ r) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (n + r)) k ⧸
        incIdealAction k n (n + r) ((SimpleGraph.cycleGraph n).edgeIdeal k)) := by
  rw [incIdealAction_cycleGraph_eq_completeGraph k hn hr]
  exact isCohenMacaulay_edgeIdeal_completeGraph k (n + r)

end CycleGraphs

/-! ### 3. Full Cohen–Macaulayness Conjecture and Antipodal Disconnection at $r = n - 4$ -/

section CycleConjectureAndStructure

/-- Conjecture characterizing Cohen–Macaulayness along the $\mathrm{Inc}(\mathbb{N})$-chain
generated by the cycle graph $C_n$ for $n \ge 6$: $I_{n+r}$ is Cohen–Macaulay if and only if
$r \ge \lfloor (n - 4) / 2 \rfloor$ and $r \ne n - 4$. -/
def cycleIncCohenMacaulayConjecture (k : Type*) [Field k] : Prop :=
  ∀ ⦃n r : ℕ⦄, 6 ≤ n →
    (TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (n + r)) k ⧸
        incIdealAction k n (n + r) ((SimpleGraph.cycleGraph n).edgeIdeal k)) ↔
      (n - 4) / 2 ≤ r ∧ r ≠ n - 4)

/-- Definitional formula for `cycleIncCohenMacaulayConjecture`. -/
lemma cycleIncCohenMacaulayConjecture_def (k : Type*) [Field k] :
    cycleIncCohenMacaulayConjecture k =
      (∀ ⦃n r : ℕ⦄, 6 ≤ n →
        (TauCeti.Ring.IsCohenMacaulay
          (MvPolynomial (Fin (n + r)) k ⧸
            incIdealAction k n (n + r) ((SimpleGraph.cycleGraph n).edgeIdeal k)) ↔
          (n - 4) / 2 ≤ r ∧ r ≠ n - 4)) := (rfl)

/-- Unfolding equivalence for `cycleIncCohenMacaulayConjecture`. -/
@[simp, grind =]
lemma cycleIncCohenMacaulayConjecture_iff {k : Type*} [Field k] :
    cycleIncCohenMacaulayConjecture k ↔
      ∀ ⦃n r : ℕ⦄, 6 ≤ n →
        (TauCeti.Ring.IsCohenMacaulay
          (MvPolynomial (Fin (n + r)) k ⧸
            incIdealAction k n (n + r) ((SimpleGraph.cycleGraph n).edgeIdeal k)) ↔
          (n - 4) / 2 ≤ r ∧ r ≠ n - 4) :=
  Iff.rfl

/-- At the critical value $r = n - 4$ ($n \ge 6$), the complement of
$\mathrm{Inc}(\mathbb{N})_{n,n+(n-4)}(C_n)$ is the antipodal matching: two vertices are adjacent
in the complement if and only if their distance is exactly $n - 2 = (n + (n - 4)) / 2$. -/
theorem compl_incGraphAction_cycleGraph_antipodal {n : ℕ} (hn : 6 ≤ n)
    (u v : Fin (n + (n - 4))) :
    ((incGraphAction n (n + (n - 4)) (SimpleGraph.cycleGraph n))ᶜ).Adj u v ↔
      Nat.dist u.val v.val = n - 2 := by
  rw [compl_incGraphAction_cycleGraph_adj_iff (by omega) (n - 4) u v]
  omega

private lemma mod_eq_of_antipodal_walk {n : ℕ} (hn : 6 ≤ n)
    {u v : Fin (n + (n - 4))}
    (p : ((incGraphAction n (n + (n - 4)) (SimpleGraph.cycleGraph n))ᶜ).Walk u v) :
    u.val % (n - 2) = v.val % (n - 2) := by
  induction p with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    have hdist : Nat.dist x.val y.val = n - 2 :=
      (compl_incGraphAction_cycleGraph_antipodal hn x y).mp hxy
    have hstep : x.val % (n - 2) = y.val % (n - 2) := by
      rcases le_total x.val y.val with hle | hle
      · have hy : y.val = x.val + (n - 2) := by
          rw [Nat.dist_eq_sub_of_le hle] at hdist
          omega
        rw [hy, Nat.add_mod_right]
      · have hx : x.val = y.val + (n - 2) := by
          rw [Nat.dist_eq_sub_of_le_right hle] at hdist
          omega
        rw [hx, Nat.add_mod_right]
    exact hstep.trans ih

/-- At $r = n - 4$ ($n \ge 6$), the complement of $\mathrm{Inc}(\mathbb{N})_{n,n+(n-4)}(C_n)$ is
disconnected (it decomposes into $n - 2 \ge 4$ disjoint antipodal edges). -/
theorem not_preconnected_compl_incGraphAction_cycleGraph {n : ℕ} (hn : 6 ≤ n) :
    ¬ ((incGraphAction n (n + (n - 4)) (SimpleGraph.cycleGraph n))ᶜ).Preconnected := by
  intro hconn
  let v₀ : Fin (n + (n - 4)) := ⟨0, by omega⟩
  let v₁ : Fin (n + (n - 4)) := ⟨1, by omega⟩
  obtain ⟨p⟩ := hconn v₀ v₁
  have hmod := mod_eq_of_antipodal_walk hn p
  have h0 : (0 : ℕ) % (n - 2) = 0 := Nat.zero_mod (n - 2)
  have h1 : (1 : ℕ) % (n - 2) = 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only [v₀, v₁] at hmod
  omega

/-- For $n \ge 6$ and $\lfloor (n - 4) / 2 \rfloor \le r \le n - 4$, the independence complex of
$\mathrm{Inc}(\mathbb{N})_{n,n+r}(C_n)$ is pure of dimension $1$. -/
theorem isPure_one_indepComplex_incGraphAction_cycleGraph {n r : ℕ} (hn : 6 ≤ n)
    (hr₁ : (n - 4) / 2 ≤ r) (hr₂ : r ≤ n - 4) :
    (incGraphAction n (n + r) (SimpleGraph.cycleGraph n)).indepComplex.IsPure 1 := by
  refine isPure_one_indepComplex_of_card_le_two ?_ ?_
  · intro S hS
    by_contra hgt
    have hcard3 : 3 ≤ S.card := by omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hSne
    have hxS : x ∈ S := Finset.min'_mem S hSne
    have hS1ne : (S.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hxS]
      omega
    let y := (S.erase x).min' hS1ne
    have hy1 : y ∈ S.erase x := Finset.min'_mem (S.erase x) hS1ne
    have hyS : y ∈ S := Finset.mem_of_mem_erase hy1
    have hxy : x < y := lt_of_le_of_ne (Finset.min'_le S y hyS) (Finset.ne_of_mem_erase hy1).symm
    have hS2ne : ((S.erase x).erase y).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hxS]
      omega
    obtain ⟨z, hz2⟩ := hS2ne
    have hz1 : z ∈ S.erase x := Finset.mem_of_mem_erase hz2
    have hzS : z ∈ S := Finset.mem_of_mem_erase hz1
    have hyz : y < z :=
      lt_of_le_of_ne (Finset.min'_le (S.erase x) z hz1) (Finset.ne_of_mem_erase hz2).symm
    have hxz : x < z := lt_trans hxy hyz
    have hxy_c : ((incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ).Adj x y :=
      (SimpleGraph.compl_adj _ _ _).mpr ⟨hxy.ne, hS hxS hyS hxy.ne⟩
    have hyz_c : ((incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ).Adj y z :=
      (SimpleGraph.compl_adj _ _ _).mpr ⟨hyz.ne, hS hyS hzS hyz.ne⟩
    have hxz_c : ((incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ).Adj x z :=
      (SimpleGraph.compl_adj _ _ _).mpr ⟨hxz.ne, hS hxS hzS hxz.ne⟩
    have hdxy := (compl_incGraphAction_cycleGraph_adj_iff (by omega) r x y).mp hxy_c
    have hdyz := (compl_incGraphAction_cycleGraph_adj_iff (by omega) r y z).mp hyz_c
    have hdxz := (compl_incGraphAction_cycleGraph_adj_iff (by omega) r x z).mp hxz_c
    rw [Nat.dist_eq_sub_of_le hxy.le] at hdxy
    rw [Nat.dist_eq_sub_of_le hyz.le] at hdyz
    rw [Nat.dist_eq_sub_of_le hxz.le] at hdxz
    have hxy' : x.val < y.val := Fin.lt_def.mp hxy
    have hyz' : y.val < z.val := Fin.lt_def.mp hyz
    omega
  · intro v
    by_cases hv : v.val + (r + 2) < n + r
    · let w : Fin (n + r) := ⟨v.val + (r + 2), hv⟩
      have hadj : ((incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ).Adj v w := by
        rw [compl_incGraphAction_cycleGraph_adj_iff (by omega) r v w,
          Nat.dist_eq_sub_of_le (by dsimp [w]; omega)]
        dsimp [w]; omega
      obtain ⟨hne, hnadj⟩ := (SimpleGraph.compl_adj _ _ _).mp hadj
      exact ⟨w, hne.symm, hnadj⟩
    · let w : Fin (n + r) := ⟨v.val - (r + 2), by omega⟩
      have hadj : ((incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ).Adj v w := by
        rw [compl_incGraphAction_cycleGraph_adj_iff (by omega) r v w,
          Nat.dist_eq_sub_of_le_right (by dsimp [w]; omega)]
        dsimp [w]; omega
      obtain ⟨hne, hnadj⟩ := (SimpleGraph.compl_adj _ _ _).mp hadj
      exact ⟨w, hne.symm, hnadj⟩

/-- At $r = n - 4$ ($n \ge 6$), the $1$-dimensional independence complex of
$\mathrm{Inc}(\mathbb{N})_{n,n+(n-4)}(C_n)$ is not shellable (because its $1$-skeleton is
disconnected). -/
theorem not_isShellable_one_indepComplex_incGraphAction_cycleGraph_antipodal {n : ℕ}
    (hn : 6 ≤ n) :
    ¬ (incGraphAction n (n + (n - 4)) (SimpleGraph.cycleGraph n)).indepComplex.IsShellable 1 := by
  rw [AbstractSimplicialComplex.isShellable_one_iff_preconnected,
    SimpleGraph.oneSkeleton_indepComplex]
  rintro ⟨_, hconn⟩
  exact not_preconnected_compl_incGraphAction_cycleGraph hn hconn

/-- For $n \ge 6$ and $r \le n - 5$, the complement of $\mathrm{Inc}(\mathbb{N})_{n,n+r}(C_n)$ is
preconnected (consecutive vertices are linked by a $2$-edge path using steps of lengths $r + 2$
and $r + 3$). -/
theorem preconnected_compl_incGraphAction_cycleGraph {n r : ℕ} (hn : 6 ≤ n) (hr : r ≤ n - 5) :
    ((incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ).Preconnected := by
  let H := (incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ
  have hreach0 : ∀ k : ℕ, (hk : k < n + r) → H.Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < n + r := by omega
      refine (ih hk').trans ?_
      by_cases hle : k + (r + 3) < n + r
      · let w : Fin (n + r) := ⟨k + (r + 3), hle⟩
        have h1 : H.Adj ⟨k, hk'⟩ w := by
          rw [compl_incGraphAction_cycleGraph_adj_iff (by omega) r,
            Nat.dist_eq_sub_of_le (by dsimp [w]; omega)]
          dsimp [w]; omega
        have h2 : H.Adj w ⟨k + 1, hk⟩ := by
          rw [compl_incGraphAction_cycleGraph_adj_iff (by omega) r,
            Nat.dist_eq_sub_of_le_right (by dsimp [w]; omega)]
          dsimp [w]; omega
        exact h1.reachable.trans h2.reachable
      · let w : Fin (n + r) := ⟨k - (r + 2), by omega⟩
        have h1 : H.Adj ⟨k, hk'⟩ w := by
          rw [compl_incGraphAction_cycleGraph_adj_iff (by omega) r,
            Nat.dist_eq_sub_of_le_right (by dsimp [w]; omega)]
          dsimp [w]; omega
        have h2 : H.Adj w ⟨k + 1, hk⟩ := by
          rw [compl_incGraphAction_cycleGraph_adj_iff (by omega) r,
            Nat.dist_eq_sub_of_le (by dsimp [w]; omega)]
          dsimp [w]; omega
        exact h1.reachable.trans h2.reachable
  intro u v
  exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)

/-- Sufficiency direction of the cycle-graph Cohen–Macaulayness conjecture: for every field $k$,
$n \ge 6$, and $r \ge \lfloor (n - 4) / 2 \rfloor$ with $r \ne n - 4$, the quotient by
$\mathrm{Inc}(\mathbb{N})_{n,n+r}(I(C_n))$ is Cohen–Macaulay. -/
theorem isCohenMacaulay_incIdealAction_cycleGraph_of_ge_half (k : Type*) [Field k]
    {n r : ℕ} (hn : 6 ≤ n) (hr₁ : (n - 4) / 2 ≤ r) (hr₂ : r ≠ n - 4) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (n + r)) k ⧸
        incIdealAction k n (n + r) ((SimpleGraph.cycleGraph n).edgeIdeal k)) := by
  by_cases hcompl : n - 3 ≤ r
  · exact isCohenMacaulay_incIdealAction_cycleGraph k (by omega) hcompl
  · have hr5 : r ≤ n - 5 := by omega
    rw [incIdealAction_edgeIdeal]
    refine SimpleGraph.isCohenMacaulay_edgeRing_of_indepComplex k
      (isPure_one_indepComplex_incGraphAction_cycleGraph hn hr₁ (by omega)) ?_
    rw [SimpleGraph.oneSkeleton_indepComplex]
    exact preconnected_compl_incGraphAction_cycleGraph hn hr5

end CycleConjectureAndStructure

/-! ### 4. Concrete Example: $C_9$ under $\mathrm{Inc}(\mathbb{N})$ -/

section ExampleNine

/-- For $n = 9$ and $r = 5$, the complement of $\mathrm{Inc}(\mathbb{N})_{9,14}(C_9)$ is the
perfect matching of seven disjoint antipodal edges $\{i, i + 7\}$ on `Fin 14`. -/
theorem compl_incGraphAction_cycleGraph_nine_five_adj_iff :
    ∀ u v : Fin 14,
      ((incGraphAction 9 (9 + 5) (SimpleGraph.cycleGraph 9))ᶜ).Adj u v ↔
        Nat.dist u.val v.val = 7 :=
  compl_incGraphAction_cycleGraph_antipodal (n := 9) (by omega)

/-- For $n = 9$ and $r = 5$, the complement of $\mathrm{Inc}(\mathbb{N})_{9,14}(C_9)$ is
disconnected. -/
theorem not_preconnected_compl_incGraphAction_cycleGraph_nine_five :
    ¬ ((incGraphAction 9 (9 + 5) (SimpleGraph.cycleGraph 9))ᶜ).Preconnected :=
  not_preconnected_compl_incGraphAction_cycleGraph (n := 9) (by omega)

/-- For $n = 9$ and every $r \ge 2$ with $r \ne 5$, the quotient by
$\mathrm{Inc}(\mathbb{N})_{9,9+r}(I(C_9))$ is Cohen–Macaulay over any field $k$. -/
theorem isCohenMacaulay_incIdealAction_cycleGraph_nine (k : Type*) [Field k]
    {r : ℕ} (hr₁ : 2 ≤ r) (hr₂ : r ≠ 5) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (9 + r)) k ⧸
        incIdealAction k 9 (9 + r) ((SimpleGraph.cycleGraph 9).edgeIdeal k)) :=
  isCohenMacaulay_incIdealAction_cycleGraph_of_ge_half k (n := 9) (by omega) hr₁ hr₂

private lemma maximal_isIndepSet_of_compl_dist {n r : ℕ} (hn : 3 ≤ n)
    {S : Finset (Fin (n + r))}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      r + 2 ≤ Nat.dist x.val y.val ∧ Nat.dist x.val y.val ≤ n - 2)
    (hmax : ∀ v : Fin (n + r), v ∉ S →
      ∃ u ∈ S, ¬ (r + 2 ≤ Nat.dist v.val u.val ∧ Nat.dist v.val u.val ≤ n - 2)) :
    Maximal (fun T : Finset (Fin (n + r)) ↦
      (incGraphAction n (n + r) (SimpleGraph.cycleGraph n)).IsIndepSet (T : Set (Fin (n + r))))
      S := by
  refine ⟨fun x hx y hy hne ↦ ?_, fun T hT hST v hvT ↦ ?_⟩
  · exact ((SimpleGraph.compl_adj _ _ _).mp
      ((compl_incGraphAction_cycleGraph_adj_iff hn r x y).mpr (hS x hx y hy hne))).2
  · by_contra hvS
    obtain ⟨u, huS, hnot⟩ := hmax v hvS
    have hne : v ≠ u := fun h ↦ hvS (h ▸ huS)
    have hnc : ¬ ((incGraphAction n (n + r) (SimpleGraph.cycleGraph n))ᶜ).Adj v u := by
      rwa [compl_incGraphAction_cycleGraph_adj_iff hn r v u]
    have hadj : (incGraphAction n (n + r) (SimpleGraph.cycleGraph n)).Adj v u := by
      by_contra hnadj
      exact hnc ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hnadj⟩)
    exact hT hvT (hST huS) hne hadj

/-- For $n = 9$ and $r = 0$, $\mathrm{Inc}(\mathbb{N})_{9,9}(I(C_9)) = I(C_9)$ is not
Cohen–Macaulay (its independence complex has maximal faces `{0, 3, 6}` of size $3$ and
`{0, 2, 4, 6}` of size $4$). -/
theorem not_isCohenMacaulay_incIdealAction_cycleGraph_nine_zero (k : Type*) [Field k] :
    ¬ TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (9 + 0)) k ⧸
        incIdealAction k 9 (9 + 0) ((SimpleGraph.cycleGraph 9).edgeIdeal k)) := by
  rw [incIdealAction_edgeIdeal]
  intro hCM
  have h1 : Maximal (fun T : Finset (Fin 9) ↦
      (incGraphAction 9 (9 + 0) (SimpleGraph.cycleGraph 9)).IsIndepSet (T : Set (Fin 9)))
      ({0, 3, 6} : Finset (Fin 9)) :=
    maximal_isIndepSet_of_compl_dist (n := 9) (r := 0) (by omega) (by decide) (by decide)
  have h2 : Maximal (fun T : Finset (Fin 9) ↦
      (incGraphAction 9 (9 + 0) (SimpleGraph.cycleGraph 9)).IsIndepSet (T : Set (Fin 9)))
      ({0, 2, 4, 6} : Finset (Fin 9)) :=
    maximal_isIndepSet_of_compl_dist (n := 9) (r := 0) (by omega) (by decide) (by decide)
  have hcard := SimpleGraph.card_eq_of_isCohenMacaulay_edgeRing hCM h1 h2
  norm_num at hcard

/-- For $n = 9$ and $r = 1$, $\mathrm{Inc}(\mathbb{N})_{9,10}(I(C_9))$ is not Cohen–Macaulay
(its independence complex has maximal faces `{0, 5}` of size $2$ and `{0, 3, 6}` of size $3$). -/
theorem not_isCohenMacaulay_incIdealAction_cycleGraph_nine_one (k : Type*) [Field k] :
    ¬ TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (9 + 1)) k ⧸
        incIdealAction k 9 (9 + 1) ((SimpleGraph.cycleGraph 9).edgeIdeal k)) := by
  rw [incIdealAction_edgeIdeal]
  intro hCM
  have h1 : Maximal (fun T : Finset (Fin 10) ↦
      (incGraphAction 9 (9 + 1) (SimpleGraph.cycleGraph 9)).IsIndepSet (T : Set (Fin 10)))
      ({0, 5} : Finset (Fin 10)) :=
    maximal_isIndepSet_of_compl_dist (n := 9) (r := 1) (by omega) (by decide) (by decide)
  have h2 : Maximal (fun T : Finset (Fin 10) ↦
      (incGraphAction 9 (9 + 1) (SimpleGraph.cycleGraph 9)).IsIndepSet (T : Set (Fin 10)))
      ({0, 3, 6} : Finset (Fin 10)) :=
    maximal_isIndepSet_of_compl_dist (n := 9) (r := 1) (by omega) (by decide) (by decide)
  have hcard := SimpleGraph.card_eq_of_isCohenMacaulay_edgeRing hCM h1 h2
  norm_num at hcard

end ExampleNine

end Papers.arxiv_2609_03566
