module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BorchardtIdentity
public import Papers.arxiv_2609_17082.UpperBoundsReductions

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality Fooling-Set Lower Bounds, Sparse Difference, and Bilinear Reductions (§1, §3.2–§3.4)

This module formalizes Sections 3.2–3.4 and Theorems 1.2 & 1.3 of `arXiv:2609.17082` under
standard Lean axioms:
* **Lemmas 3.3 & 3.4, Theorem 1.3, and Theorem 3.5**: exact $2n$ deterministic complexity of
  $V(X - Y)$ and $V(\mathsf{UEQ}_n)$ over $\mathbb{R}$ and $\mathbb{C}$.
* **Observation 3.6, Theorem 3.7, Proposition 3.8, Theorem 3.9, and Theorem 1.2**:
  deterministic lower bound and Kayal multipoint-evaluation randomized upper bound for
  $V(\mathsf{SD}_{n,k})$.
* **Observation 3.10**: exact rank-$r$ equivalence between $\mathsf{BF}_{n,A}$ and $\mathsf{IP}_r$.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators _root_.Matrix
open Set Polynomial MvPolynomial PaperLib

/-! ### Lemmas 3.3 & 3.4, Theorem 1.3 (`thm:EQ-lbd`), and Theorem 3.5 (`main.tex:687-799`) -/

/-- Root-to-leaf path in a `RealProtocolTree`. -/
inductive RealTreePath {n : ℕ} : ∀ {m : ℕ}, RealProtocolTree n m → Type
  | leaf {m : ℕ} {acc : Bool} : RealTreePath (.leaf (m := m) acc)
  | ltStep {m : ℕ} {sp : Party} {msg : MvPolynomial (Fin n) ℝ}
      {test : MvPolynomial (Fin (m + 1)) ℝ}
      {ltC eqC gtC : RealProtocolTree n (m + 1)}
      (rest : RealTreePath ltC) :
      RealTreePath (.node sp msg test ltC eqC gtC)
  | eqStep {m : ℕ} {sp : Party} {msg : MvPolynomial (Fin n) ℝ}
      {test : MvPolynomial (Fin (m + 1)) ℝ}
      {ltC eqC gtC : RealProtocolTree n (m + 1)}
      (rest : RealTreePath eqC) :
      RealTreePath (.node sp msg test ltC eqC gtC)
  | gtStep {m : ℕ} {sp : Party} {msg : MvPolynomial (Fin n) ℝ}
      {test : MvPolynomial (Fin (m + 1)) ℝ}
      {ltC eqC gtC : RealProtocolTree n (m + 1)}
      (rest : RealTreePath gtC) :
      RealTreePath (.node sp msg test ltC eqC gtC)

/-- Leaf acceptance label of a `RealTreePath`. -/
def RealTreePath.leafVal {n : ℕ} : ∀ {m : ℕ} {T : RealProtocolTree n m}, RealTreePath T → Bool
  | _, .leaf acc, .leaf => acc
  | _, _, .ltStep rest => rest.leafVal
  | _, _, .eqStep rest => rest.leafVal
  | _, _, .gtStep rest => rest.leafVal

/-- Number of Alice messages along a `RealTreePath`. -/
def RealTreePath.aliceCount {n : ℕ} : ∀ {m : ℕ} {T : RealProtocolTree n m}, RealTreePath T → ℕ
  | _, .leaf _, .leaf => 0
  | _, .node .alice _ _ _ _ _, .ltStep rest => rest.aliceCount + 1
  | _, .node .bob _ _ _ _ _, .ltStep rest => rest.aliceCount
  | _, .node .alice _ _ _ _ _, .eqStep rest => rest.aliceCount + 1
  | _, .node .bob _ _ _ _ _, .eqStep rest => rest.aliceCount
  | _, .node .alice _ _ _ _ _, .gtStep rest => rest.aliceCount + 1
  | _, .node .bob _ _ _ _ _, .gtStep rest => rest.aliceCount

/-- Number of Bob messages along a `RealTreePath`. -/
def RealTreePath.bobCount {n : ℕ} : ∀ {m : ℕ} {T : RealProtocolTree n m}, RealTreePath T → ℕ
  | _, .leaf _, .leaf => 0
  | _, .node .alice _ _ _ _ _, .ltStep rest => rest.bobCount
  | _, .node .bob _ _ _ _ _, .ltStep rest => rest.bobCount + 1
  | _, .node .alice _ _ _ _ _, .eqStep rest => rest.bobCount
  | _, .node .bob _ _ _ _ _, .eqStep rest => rest.bobCount + 1
  | _, .node .alice _ _ _ _ _, .gtStep rest => rest.bobCount
  | _, .node .bob _ _ _ _ _, .gtStep rest => rest.bobCount + 1

/-- Alice's message polynomials along `π` (`main.tex:739`). -/
def RealTreePath.aliceMsgs {n : ℕ} :
    ∀ {m : ℕ} {T : RealProtocolTree n m} (π : RealTreePath T),
      Fin π.aliceCount → MvPolynomial (Fin n) ℝ
  | _, .leaf _, .leaf => Fin.elim0
  | _, .node .alice msg _ _ _ _, .ltStep rest => Fin.cons msg rest.aliceMsgs
  | _, .node .bob _ _ _ _ _, .ltStep rest => rest.aliceMsgs
  | _, .node .alice msg _ _ _ _, .eqStep rest => Fin.cons msg rest.aliceMsgs
  | _, .node .bob _ _ _ _ _, .eqStep rest => rest.aliceMsgs
  | _, .node .alice msg _ _ _ _, .gtStep rest => Fin.cons msg rest.aliceMsgs
  | _, .node .bob _ _ _ _ _, .gtStep rest => rest.aliceMsgs

/-- Bob's message polynomials along `π` (`main.tex:741`). -/
def RealTreePath.bobMsgs {n : ℕ} :
    ∀ {m : ℕ} {T : RealProtocolTree n m} (π : RealTreePath T),
      Fin π.bobCount → MvPolynomial (Fin n) ℝ
  | _, .leaf _, .leaf => Fin.elim0
  | _, .node .alice _ _ _ _ _, .ltStep rest => rest.bobMsgs
  | _, .node .bob msg _ _ _ _, .ltStep rest => Fin.cons msg rest.bobMsgs
  | _, .node .alice _ _ _ _ _, .eqStep rest => rest.bobMsgs
  | _, .node .bob msg _ _ _ _, .eqStep rest => Fin.cons msg rest.bobMsgs
  | _, .node .alice _ _ _ _ _, .gtStep rest => rest.bobMsgs
  | _, .node .bob msg _ _ _ _, .gtStep rest => Fin.cons msg rest.bobMsgs

/-- Predicate that input `u` from transcript prefix `tr` follows `π`. -/
def RealTreePath.FollowsFrom {n : ℕ} :
    ∀ {m : ℕ} {T : RealProtocolTree n m},
      RealTreePath T → (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → Prop
  | _, .leaf _, .leaf, _, _ => True
  | _, .node sp msg test _ _ _, .ltStep rest, tr, u =>
    let h := match sp with | .alice => MvPolynomial.eval u.1 msg | .bob => MvPolynomial.eval u.2 msg
    MvPolynomial.eval (Fin.snoc tr h) test < 0 ∧ rest.FollowsFrom (Fin.snoc tr h) u
  | _, .node sp msg test _ _ _, .eqStep rest, tr, u =>
    let h := match sp with | .alice => MvPolynomial.eval u.1 msg | .bob => MvPolynomial.eval u.2 msg
    MvPolynomial.eval (Fin.snoc tr h) test = 0 ∧ rest.FollowsFrom (Fin.snoc tr h) u
  | _, .node sp msg test _ _ _, .gtStep rest, tr, u =>
    let h := match sp with | .alice => MvPolynomial.eval u.1 msg | .bob => MvPolynomial.eval u.2 msg
    0 < MvPolynomial.eval (Fin.snoc tr h) test ∧ rest.FollowsFrom (Fin.snoc tr h) u

theorem RealTreePath.aliceCount_add_bobCount_le_cost {n m : ℕ} {T : RealProtocolTree n m}
    (π : RealTreePath T) :
    π.aliceCount + π.bobCount ≤ T.cost := by
  induction π with
  | leaf => simp [aliceCount, bobCount]
  | @ltStep _ sp _ _ _ _ _ _ ih =>
    cases sp <;> (simp only [aliceCount, bobCount, RealProtocolTree.cost_node]; have := ih; omega)
  | @eqStep _ sp _ _ _ _ _ _ ih =>
    cases sp <;> (simp only [aliceCount, bobCount, RealProtocolTree.cost_node]; have := ih; omega)
  | @gtStep _ sp _ _ _ _ _ _ ih =>
    cases sp <;> (simp only [aliceCount, bobCount, RealProtocolTree.cost_node]; have := ih; omega)

theorem RealTreePath.evalFrom_eq_of_followsFrom {n m : ℕ} {T : RealProtocolTree n m}
    (π : RealTreePath T) {tr : Fin m → ℝ} {u : (Fin n → ℝ) × (Fin n → ℝ)}
    (h : π.FollowsFrom tr u) :
    T.evalFrom tr u = π.leafVal := by
  induction π with
  | leaf => rfl
  | @ltStep _ sp _ _ _ _ _ rest ih =>
    cases sp <;>
    · simp only [RealProtocolTree.evalFrom_node, FollowsFrom, leafVal] at h ⊢
      simp only [h.1, ↓reduceIte]; exact ih h.2
  | @eqStep _ sp _ _ _ _ _ rest ih =>
    cases sp <;>
    · simp only [RealProtocolTree.evalFrom_node, FollowsFrom, leafVal] at h ⊢
      simp only [h.1, lt_self_iff_false, ↓reduceIte]; exact ih h.2
  | @gtStep _ sp _ _ _ _ _ rest ih =>
    cases sp <;>
    · simp only [RealProtocolTree.evalFrom_node, FollowsFrom, leafVal] at h ⊢
      simp only [not_lt.mpr h.1.le, ne_of_gt h.1, ↓reduceIte]; exact ih h.2

theorem RealTreePath.followsFrom_congr_msgs {n : ℕ} :
    ∀ {m : ℕ} {T : RealProtocolTree n m} (π : RealTreePath T)
      {tr : Fin m → ℝ} {u u' : (Fin n → ℝ) × (Fin n → ℝ)},
      π.FollowsFrom tr u →
      (∀ i : Fin π.aliceCount,
        MvPolynomial.eval u'.1 (π.aliceMsgs i) = MvPolynomial.eval u.1 (π.aliceMsgs i)) →
      (∀ j : Fin π.bobCount,
        MvPolynomial.eval u'.2 (π.bobMsgs j) = MvPolynomial.eval u.2 (π.bobMsgs j)) →
      π.FollowsFrom tr u'
  | _, .leaf _, .leaf, _, _, _, _, _, _ => trivial
  | _, .node .alice msg _ _ _ _, .ltStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.1 msg = MvPolynomial.eval u.1 msg :=
      hA ⟨0, Nat.succ_pos rest.aliceCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 (fun i ↦ hA i.succ) hB⟩
  | _, .node .bob msg _ _ _ _, .ltStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.2 msg = MvPolynomial.eval u.2 msg :=
      hB ⟨0, Nat.succ_pos rest.bobCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 hA (fun j ↦ hB j.succ)⟩
  | _, .node .alice msg _ _ _ _, .eqStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.1 msg = MvPolynomial.eval u.1 msg :=
      hA ⟨0, Nat.succ_pos rest.aliceCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 (fun i ↦ hA i.succ) hB⟩
  | _, .node .bob msg _ _ _ _, .eqStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.2 msg = MvPolynomial.eval u.2 msg :=
      hB ⟨0, Nat.succ_pos rest.bobCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 hA (fun j ↦ hB j.succ)⟩
  | _, .node .alice msg _ _ _ _, .gtStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.1 msg = MvPolynomial.eval u.1 msg :=
      hA ⟨0, Nat.succ_pos rest.aliceCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 (fun i ↦ hA i.succ) hB⟩
  | _, .node .bob msg _ _ _ _, .gtStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.2 msg = MvPolynomial.eval u.2 msg :=
      hB ⟨0, Nat.succ_pos rest.bobCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 hA (fun j ↦ hB j.succ)⟩

private theorem continuous_eval_mvPoly {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] {n : ℕ} (q : MvPolynomial (Fin n) 𝕜) :
    Continuous (fun x : Fin n → 𝕜 ↦ MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun x : Fin n → 𝕜 ↦ MvPolynomial.eval x (MvPolynomial.C c)) = fun _ ↦ c := by
      funext x; simp
    rw [hfn]; exact continuous_const
  | add r s hr hs =>
    have hfn : (fun x : Fin n → 𝕜 ↦ MvPolynomial.eval x (r + s)) =
        fun x ↦ MvPolynomial.eval x r + MvPolynomial.eval x s := by funext x; simp
    rw [hfn]; exact hr.add hs
  | mul_X r i hr =>
    have hfn : (fun x : Fin n → 𝕜 ↦ MvPolynomial.eval x (r * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x r * x i := by funext x; simp
    rw [hfn]; exact hr.mul (continuous_apply (A := fun _ ↦ 𝕜) i)

private theorem exists_common_path_real_from {n : ℕ} :
    ∀ {m : ℕ} (T : RealProtocolTree n m) (trPoly : Fin m → MvPolynomial (Fin n) ℝ)
      {W : Set (Fin n → ℝ)}, IsOpen W → W.Nonempty →
      ∃ (U : Set (Fin n → ℝ)) (π : RealTreePath T),
        IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧
        ∀ x ∈ U, π.FollowsFrom (fun k ↦ MvPolynomial.eval x (trPoly k)) (x, x)
  | _, .leaf _, _, W, hW, hne =>
    ⟨W, .leaf, hW, hne, Subset.rfl, fun _ _ ↦ trivial⟩
  | _, .node sp msg test ltC eqC gtC, trPoly, W, hW, hne => by
    let trPoly' := Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) ℝ) trPoly msg
    let P_diag : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval trPoly' test
    have heval_diag (x : Fin n → ℝ) :
        MvPolynomial.eval
          (Fin.snoc (fun k ↦ MvPolynomial.eval x (trPoly k))
            (match sp with
              | .alice => MvPolynomial.eval x msg
              | .bob => MvPolynomial.eval x msg)) test =
        MvPolynomial.eval x P_diag := by
      have hsnoc :
          Fin.snoc (fun k ↦ MvPolynomial.eval x (trPoly k))
            (match sp with
              | .alice => MvPolynomial.eval x msg
              | .bob => MvPolynomial.eval x msg) =
          fun k ↦ MvPolynomial.eval x (trPoly' k) := by
        ext k
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · simp [trPoly']
        · cases sp <;> simp [trPoly']
      rw [hsnoc]
      induction test using MvPolynomial.induction_on with
      | C c => simp [P_diag]
      | add p q hp hq => simp only [P_diag, map_add] at hp hq ⊢; rw [hp, hq]
      | mul_X p k hp =>
        simp only [P_diag, map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X] at hp ⊢
        rw [hp]
    by_cases hall0 : ∀ x ∈ W, MvPolynomial.eval x P_diag = 0
    · obtain ⟨U, rest, hUo, hUne, hUW, hfol⟩ :=
        exists_common_path_real_from eqC trPoly' hW hne
      refine ⟨U, .eqStep rest, hUo, hUne, hUW, fun x hx ↦ ?_⟩
      change MvPolynomial.eval _ test = 0 ∧ _
      rw [heval_diag x]
      refine ⟨hall0 x (hUW hx), ?_⟩
      convert hfol x hx using 1
      ext k
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · simp [trPoly']
      · cases sp <;> simp [trPoly']
    · push Not at hall0
      obtain ⟨x₀, hx₀W, hx₀_ne⟩ := hall0
      have hcont := continuous_eval_mvPoly P_diag
      rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
      · let W' := W ∩ {x | MvPolynomial.eval x P_diag < 0}
        have hW'_open : IsOpen W' := hW.inter (isOpen_lt hcont continuous_const)
        have hW'_ne : W'.Nonempty := ⟨x₀, hx₀W, hlt⟩
        obtain ⟨U, rest, hUo, hUne, hUW', hfol⟩ :=
          exists_common_path_real_from ltC trPoly' hW'_open hW'_ne
        refine ⟨U, .ltStep rest, hUo, hUne, hUW'.trans inter_subset_left, fun x hx ↦ ?_⟩
        change MvPolynomial.eval _ test < 0 ∧ _
        rw [heval_diag x]
        refine ⟨(hUW' hx).2, ?_⟩
        convert hfol x hx using 1
        ext k
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · simp [trPoly']
        · cases sp <;> simp [trPoly']
      · let W' := W ∩ {x | 0 < MvPolynomial.eval x P_diag}
        have hW'_open : IsOpen W' := hW.inter (isOpen_lt continuous_const hcont)
        have hW'_ne : W'.Nonempty := ⟨x₀, hx₀W, hgt⟩
        obtain ⟨U, rest, hUo, hUne, hUW', hfol⟩ :=
          exists_common_path_real_from gtC trPoly' hW'_open hW'_ne
        refine ⟨U, .gtStep rest, hUo, hUne, hUW'.trans inter_subset_left, fun x hx ↦ ?_⟩
        change 0 < MvPolynomial.eval _ test ∧ _
        rw [heval_diag x]
        refine ⟨(hUW' hx).2, ?_⟩
        convert hfol x hx using 1
        ext k
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · simp [trPoly']
        · cases sp <;> simp [trPoly']

/-- **Lemma 3.3 over $\mathbb{R}$ (`lem:equality-common-path`, `main.tex:692-734`)**: for any
deterministic protocol $C$ recognizing $V(X - Y)$ over $\mathbb{R}$ (or restricted to any nonempty
open set $W \subseteq \mathbb{R}^n$), there exist a nonempty open set $U \subseteq W$ and an
accepting path $\pi$ in $C$ followed by $(X, X)$ for every $X \in U$. -/
theorem exists_common_path_real {n : ℕ} (C : RealDetProtocol n)
    {S : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hC : C.recognizes S)
    {W : Set (Fin n → ℝ)} (hW : IsOpen W) (hne : W.Nonempty)
    (hdiag : ∀ x ∈ W, (x, x) ∈ S) :
    ∃ (U : Set (Fin n → ℝ)) (π : RealTreePath C),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ π.leafVal = true ∧
      ∀ x ∈ U, π.FollowsFrom Fin.elim0 (x, x) := by
  obtain ⟨U, π, hUo, hUne, hUW, hfol⟩ :=
    exists_common_path_real_from C Fin.elim0 hW hne
  have hfol0 (x : Fin n → ℝ) (hx : x ∈ U) : π.FollowsFrom Fin.elim0 (x, x) := by
    convert hfol x hx using 1
  have ⟨x₀, hx₀⟩ := hUne
  have hleaf : π.leafVal = true := by
    rw [← π.evalFrom_eq_of_followsFrom (hfol0 x₀ hx₀)]
    exact (hC (x₀, x₀)).mpr (hdiag x₀ (hUW hx₀))
  exact ⟨U, π, hUo, hUne, hUW, hleaf, hfol0⟩

/-- **Lemma 3.4 over $\mathbb{R}$ (`lem:equality-message-injectivity`, `main.tex:745-759`)**: if
every $(X, X)$ ($X \in U$) follows an accepting path $\pi$ of a protocol $C$ recognizing $S$, and
$S \cap (U \times U)$ is the diagonal, then both message maps $A_\pi$ and $B_\pi$ are injective on
$U$. -/
theorem injOn_aliceMsgs_bobMsgs_real {n : ℕ} {C : RealDetProtocol n}
    {S : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hC : C.recognizes S)
    {U : Set (Fin n → ℝ)} (π : RealTreePath C) (hleaf : π.leafVal = true)
    (hfol : ∀ x ∈ U, π.FollowsFrom Fin.elim0 (x, x))
    (hfool : ∀ x ∈ U, ∀ y ∈ U, (x, y) ∈ S → x = y) :
    Set.InjOn (fun x i ↦ MvPolynomial.eval x (π.aliceMsgs i)) U ∧
      Set.InjOn (fun x j ↦ MvPolynomial.eval x (π.bobMsgs j)) U := by
  refine ⟨fun x hx x' hx' hA ↦ ?_, fun x hx x' hx' hB ↦ ?_⟩
  · have hcross : π.FollowsFrom Fin.elim0 (x, x') :=
      π.followsFrom_congr_msgs (hfol x' hx') (fun i ↦ congrFun hA i) (fun _ ↦ rfl)
    have hev : C.eval (x, x') = true := by
      rw [C.eval_eq_evalFrom_of_eq Fin.elim0, π.evalFrom_eq_of_followsFrom hcross, hleaf]
    exact hfool x hx x' hx' ((hC (x, x')).mp hev)
  · have hcross : π.FollowsFrom Fin.elim0 (x, x') :=
      π.followsFrom_congr_msgs (hfol x hx) (fun _ ↦ rfl) (fun j ↦ (congrFun hB j).symm)
    have hev : C.eval (x, x') = true := by
      rw [C.eval_eq_evalFrom_of_eq Fin.elim0, π.evalFrom_eq_of_followsFrom hcross, hleaf]
    exact hfool x hx x' hx' ((hC (x, x')).mp hev)

/-- Root-to-leaf path in a `ZeroTestProtocolTree`. -/
inductive ZeroTestTreePath.{u} {F : Type u} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ}, ZeroTestProtocolTree F n m → Type u
  | leaf {m : ℕ} {acc : Bool} : ZeroTestTreePath (.leaf (m := m) acc)
  | zeroStep {m : ℕ} {sp : Party} {msg : MvPolynomial (Fin n) F}
      {test : MvPolynomial (Fin (m + 1)) F}
      {zC nzC : ZeroTestProtocolTree F n (m + 1)}
      (rest : ZeroTestTreePath zC) :
      ZeroTestTreePath (.node sp msg test zC nzC)
  | nonzeroStep {m : ℕ} {sp : Party} {msg : MvPolynomial (Fin n) F}
      {test : MvPolynomial (Fin (m + 1)) F}
      {zC nzC : ZeroTestProtocolTree F n (m + 1)}
      (rest : ZeroTestTreePath nzC) :
      ZeroTestTreePath (.node sp msg test zC nzC)

/-- Leaf acceptance label of a `ZeroTestTreePath`. -/
def ZeroTestTreePath.leafVal {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ} {T : ZeroTestProtocolTree F n m}, ZeroTestTreePath T → Bool
  | _, .leaf acc, .leaf => acc
  | _, _, .zeroStep rest => rest.leafVal
  | _, _, .nonzeroStep rest => rest.leafVal

/-- Number of Alice messages along a `ZeroTestTreePath`. -/
def ZeroTestTreePath.aliceCount {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ} {T : ZeroTestProtocolTree F n m}, ZeroTestTreePath T → ℕ
  | _, .leaf _, .leaf => 0
  | _, .node .alice _ _ _ _, .zeroStep rest => rest.aliceCount + 1
  | _, .node .bob _ _ _ _, .zeroStep rest => rest.aliceCount
  | _, .node .alice _ _ _ _, .nonzeroStep rest => rest.aliceCount + 1
  | _, .node .bob _ _ _ _, .nonzeroStep rest => rest.aliceCount

/-- Number of Bob messages along a `ZeroTestTreePath`. -/
def ZeroTestTreePath.bobCount {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ} {T : ZeroTestProtocolTree F n m}, ZeroTestTreePath T → ℕ
  | _, .leaf _, .leaf => 0
  | _, .node .alice _ _ _ _, .zeroStep rest => rest.bobCount
  | _, .node .bob _ _ _ _, .zeroStep rest => rest.bobCount + 1
  | _, .node .alice _ _ _ _, .nonzeroStep rest => rest.bobCount
  | _, .node .bob _ _ _ _, .nonzeroStep rest => rest.bobCount + 1

/-- Alice's message polynomials along `π` over `F`. -/
def ZeroTestTreePath.aliceMsgs {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ} {T : ZeroTestProtocolTree F n m} (π : ZeroTestTreePath T),
      Fin π.aliceCount → MvPolynomial (Fin n) F
  | _, .leaf _, .leaf => Fin.elim0
  | _, .node .alice msg _ _ _, .zeroStep rest => Fin.cons msg rest.aliceMsgs
  | _, .node .bob _ _ _ _, .zeroStep rest => rest.aliceMsgs
  | _, .node .alice msg _ _ _, .nonzeroStep rest => Fin.cons msg rest.aliceMsgs
  | _, .node .bob _ _ _ _, .nonzeroStep rest => rest.aliceMsgs

/-- Bob's message polynomials along `π` over `F`. -/
def ZeroTestTreePath.bobMsgs {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ} {T : ZeroTestProtocolTree F n m} (π : ZeroTestTreePath T),
      Fin π.bobCount → MvPolynomial (Fin n) F
  | _, .leaf _, .leaf => Fin.elim0
  | _, .node .alice _ _ _ _, .zeroStep rest => rest.bobMsgs
  | _, .node .bob msg _ _ _, .zeroStep rest => Fin.cons msg rest.bobMsgs
  | _, .node .alice _ _ _ _, .nonzeroStep rest => rest.bobMsgs
  | _, .node .bob msg _ _ _, .nonzeroStep rest => Fin.cons msg rest.bobMsgs

/-- Predicate that input `u` from transcript prefix `tr` follows `π`. -/
def ZeroTestTreePath.FollowsFrom {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ} {T : ZeroTestProtocolTree F n m},
      ZeroTestTreePath T → (Fin m → F) → (Fin n → F) × (Fin n → F) → Prop
  | _, .leaf _, .leaf, _, _ => True
  | _, .node sp msg test _ _, .zeroStep rest, tr, u =>
    let h := match sp with | .alice => MvPolynomial.eval u.1 msg | .bob => MvPolynomial.eval u.2 msg
    MvPolynomial.eval (Fin.snoc tr h) test = 0 ∧ rest.FollowsFrom (Fin.snoc tr h) u
  | _, .node sp msg test _ _, .nonzeroStep rest, tr, u =>
    let h := match sp with | .alice => MvPolynomial.eval u.1 msg | .bob => MvPolynomial.eval u.2 msg
    MvPolynomial.eval (Fin.snoc tr h) test ≠ 0 ∧ rest.FollowsFrom (Fin.snoc tr h) u

theorem ZeroTestTreePath.aliceCount_add_bobCount_le_cost {F : Type*} [CommSemiring F] {n m : ℕ}
    {T : ZeroTestProtocolTree F n m} (π : ZeroTestTreePath T) :
    π.aliceCount + π.bobCount ≤ T.cost := by
  induction π with
  | leaf => simp [aliceCount, bobCount]
  | @zeroStep _ sp _ _ _ _ _ ih =>
    cases sp <;>
      (simp only [aliceCount, bobCount, ZeroTestProtocolTree.cost_node]; have := ih; omega)
  | @nonzeroStep _ sp _ _ _ _ _ ih =>
    cases sp <;>
      (simp only [aliceCount, bobCount, ZeroTestProtocolTree.cost_node]; have := ih; omega)

theorem ZeroTestTreePath.evalFrom_eq_of_followsFrom {F : Type*} [CommSemiring F] {n m : ℕ}
    {T : ZeroTestProtocolTree F n m} (π : ZeroTestTreePath T)
    {tr : Fin m → F} {u : (Fin n → F) × (Fin n → F)}
    (h : π.FollowsFrom tr u) :
    T.evalFrom tr u = π.leafVal := by
  induction π with
  | leaf => rfl
  | @zeroStep _ sp _ _ _ _ rest ih =>
    cases sp <;>
    · simp only [ZeroTestProtocolTree.evalFrom_node, FollowsFrom, leafVal] at h ⊢
      simp only [h.1, ↓reduceIte]; exact ih h.2
  | @nonzeroStep _ sp _ _ _ _ rest ih =>
    cases sp <;>
    · simp only [ZeroTestProtocolTree.evalFrom_node, FollowsFrom, leafVal] at h ⊢
      simp only [h.1, ↓reduceIte]; exact ih h.2

theorem ZeroTestTreePath.followsFrom_congr_msgs {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ} {T : ZeroTestProtocolTree F n m} (π : ZeroTestTreePath T)
      {tr : Fin m → F} {u u' : (Fin n → F) × (Fin n → F)},
      π.FollowsFrom tr u →
      (∀ i : Fin π.aliceCount,
        MvPolynomial.eval u'.1 (π.aliceMsgs i) = MvPolynomial.eval u.1 (π.aliceMsgs i)) →
      (∀ j : Fin π.bobCount,
        MvPolynomial.eval u'.2 (π.bobMsgs j) = MvPolynomial.eval u.2 (π.bobMsgs j)) →
      π.FollowsFrom tr u'
  | _, .leaf _, .leaf, _, _, _, _, _, _ => trivial
  | _, .node .alice msg _ _ _, .zeroStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.1 msg = MvPolynomial.eval u.1 msg :=
      hA ⟨0, Nat.succ_pos rest.aliceCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 (fun i ↦ hA i.succ) hB⟩
  | _, .node .bob msg _ _ _, .zeroStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.2 msg = MvPolynomial.eval u.2 msg :=
      hB ⟨0, Nat.succ_pos rest.bobCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 hA (fun j ↦ hB j.succ)⟩
  | _, .node .alice msg _ _ _, .nonzeroStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.1 msg = MvPolynomial.eval u.1 msg :=
      hA ⟨0, Nat.succ_pos rest.aliceCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 (fun i ↦ hA i.succ) hB⟩
  | _, .node .bob msg _ _ _, .nonzeroStep rest, _, u, u', h, hA, hB => by
    have h0 : MvPolynomial.eval u'.2 msg = MvPolynomial.eval u.2 msg :=
      hB ⟨0, Nat.succ_pos rest.bobCount⟩
    simp only [FollowsFrom, h0] at h ⊢
    exact ⟨h.1, rest.followsFrom_congr_msgs h.2 hA (fun j ↦ hB j.succ)⟩

private theorem exists_common_path_complex_from {n : ℕ} :
    ∀ {m : ℕ} (T : ZeroTestProtocolTree ℂ n m) (trPoly : Fin m → MvPolynomial (Fin n) ℂ)
      {W : Set (Fin n → ℂ)}, IsOpen W → W.Nonempty →
      ∃ (U : Set (Fin n → ℂ)) (π : ZeroTestTreePath T),
        IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧
        ∀ x ∈ U, π.FollowsFrom (fun k ↦ MvPolynomial.eval x (trPoly k)) (x, x)
  | _, .leaf _, _, W, hW, hne =>
    ⟨W, .leaf, hW, hne, Subset.rfl, fun _ _ ↦ trivial⟩
  | _, .node sp msg test zC nzC, trPoly, W, hW, hne => by
    let trPoly' := Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) ℂ) trPoly msg
    let P_diag : MvPolynomial (Fin n) ℂ := MvPolynomial.aeval trPoly' test
    have heval_diag (x : Fin n → ℂ) :
        MvPolynomial.eval
          (Fin.snoc (fun k ↦ MvPolynomial.eval x (trPoly k))
            (match sp with
              | .alice => MvPolynomial.eval x msg
              | .bob => MvPolynomial.eval x msg)) test =
        MvPolynomial.eval x P_diag := by
      have hsnoc :
          Fin.snoc (fun k ↦ MvPolynomial.eval x (trPoly k))
            (match sp with
              | .alice => MvPolynomial.eval x msg
              | .bob => MvPolynomial.eval x msg) =
          fun k ↦ MvPolynomial.eval x (trPoly' k) := by
        ext k
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · simp [trPoly']
        · cases sp <;> simp [trPoly']
      rw [hsnoc]
      induction test using MvPolynomial.induction_on with
      | C c => simp [P_diag]
      | add p q hp hq => simp only [P_diag, map_add] at hp hq ⊢; rw [hp, hq]
      | mul_X p k hp =>
        simp only [P_diag, map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X] at hp ⊢
        rw [hp]
    by_cases hall0 : ∀ x ∈ W, MvPolynomial.eval x P_diag = 0
    · obtain ⟨U, rest, hUo, hUne, hUW, hfol⟩ :=
        exists_common_path_complex_from zC trPoly' hW hne
      refine ⟨U, .zeroStep rest, hUo, hUne, hUW, fun x hx ↦ ?_⟩
      change MvPolynomial.eval _ test = 0 ∧ _
      rw [heval_diag x]
      refine ⟨hall0 x (hUW hx), ?_⟩
      convert hfol x hx using 1
      ext k
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · simp [trPoly']
      · cases sp <;> simp [trPoly']
    · push Not at hall0
      obtain ⟨x₀, hx₀W, hx₀_ne⟩ := hall0
      have hcont := continuous_eval_mvPoly P_diag
      let W' := W ∩ {x | MvPolynomial.eval x P_diag ≠ 0}
      have hW'_open : IsOpen W' := hW.inter (isOpen_ne_fun hcont continuous_const)
      have hW'_ne : W'.Nonempty := ⟨x₀, hx₀W, hx₀_ne⟩
      obtain ⟨U, rest, hUo, hUne, hUW', hfol⟩ :=
        exists_common_path_complex_from nzC trPoly' hW'_open hW'_ne
      refine ⟨U, .nonzeroStep rest, hUo, hUne, hUW'.trans inter_subset_left, fun x hx ↦ ?_⟩
      change MvPolynomial.eval _ test ≠ 0 ∧ _
      rw [heval_diag x]
      refine ⟨(hUW' hx).2, ?_⟩
      convert hfol x hx using 1
      ext k
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · simp [trPoly']
      · cases sp <;> simp [trPoly']

/-- **Lemma 3.3 over $\mathbb{C}$ (`lem:equality-common-path`, `main.tex:692-734`)**: common
accepting path on a nonempty Euclidean open set $U \subseteq W \subseteq \mathbb{C}^n$. -/
theorem exists_common_path_complex {n : ℕ} (C : ComplexDetProtocol n)
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hC : C.recognizes S)
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) (hne : W.Nonempty)
    (hdiag : ∀ x ∈ W, (x, x) ∈ S) :
    ∃ (U : Set (Fin n → ℂ)) (π : ZeroTestTreePath C),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ π.leafVal = true ∧
      ∀ x ∈ U, π.FollowsFrom Fin.elim0 (x, x) := by
  obtain ⟨U, π, hUo, hUne, hUW, hfol⟩ :=
    exists_common_path_complex_from C Fin.elim0 hW hne
  have hfol0 (x : Fin n → ℂ) (hx : x ∈ U) : π.FollowsFrom Fin.elim0 (x, x) := by
    convert hfol x hx using 1
  have ⟨x₀, hx₀⟩ := hUne
  have hleaf : π.leafVal = true := by
    rw [← π.evalFrom_eq_of_followsFrom (hfol0 x₀ hx₀)]
    exact (hC (x₀, x₀)).mpr (hdiag x₀ (hUW hx₀))
  exact ⟨U, π, hUo, hUne, hUW, hleaf, hfol0⟩

/-- **Lemma 3.4 over $\mathbb{C}$ (`lem:equality-message-injectivity`, `main.tex:745-759`)**. -/
theorem injOn_aliceMsgs_bobMsgs_complex {n : ℕ} {C : ComplexDetProtocol n}
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hC : C.recognizes S)
    {U : Set (Fin n → ℂ)} (π : ZeroTestTreePath C) (hleaf : π.leafVal = true)
    (hfol : ∀ x ∈ U, π.FollowsFrom Fin.elim0 (x, x))
    (hfool : ∀ x ∈ U, ∀ y ∈ U, (x, y) ∈ S → x = y) :
    Set.InjOn (fun x i ↦ MvPolynomial.eval x (π.aliceMsgs i)) U ∧
      Set.InjOn (fun x j ↦ MvPolynomial.eval x (π.bobMsgs j)) U := by
  refine ⟨fun x hx x' hx' hA ↦ ?_, fun x hx x' hx' hB ↦ ?_⟩
  · have hcross : π.FollowsFrom Fin.elim0 (x, x') :=
      π.followsFrom_congr_msgs (hfol x' hx') (fun i ↦ congrFun hA i) (fun _ ↦ rfl)
    have hev : C.eval (x, x') = true := by
      rw [C.eval_eq_evalFrom_of_eq Fin.elim0, π.evalFrom_eq_of_followsFrom hcross, hleaf]
    exact hfool x hx x' hx' ((hC (x, x')).mp hev)
  · have hcross : π.FollowsFrom Fin.elim0 (x, x') :=
      π.followsFrom_congr_msgs (hfol x hx) (fun _ ↦ rfl) (fun j ↦ (congrFun hB j).symm)
    have hev : C.eval (x, x') = true := by
      rw [C.eval_eq_evalFrom_of_eq Fin.elim0, π.evalFrom_eq_of_followsFrom hcross, hleaf]
    exact hfool x hx x' hx' ((hC (x, x')).mp hev)

/-- General open-diagonal fooling-set lower bound over $\mathbb{R}$: if $S \cap (W \times W)$
coincides with the diagonal on a nonempty open set $W \subseteq \mathbb{R}^n$, then
$\mathrm{DCC}_{\mathbb{R}}(S) \ge 2n$. -/
private theorem two_mul_n_le_dccReal_of_open_diag {n : ℕ}
    {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {W : Set (Fin n → ℝ)} (hW : IsOpen W) (hne : W.Nonempty)
    (hdiag : ∀ x ∈ W, (x, x) ∈ S)
    (hfool : ∀ x ∈ W, ∀ y ∈ W, (x, y) ∈ S → x = y) :
    (2 * n : ℕ∞) ≤ dccReal S := by
  refine le_iInf₂ fun C hC ↦ ?_
  obtain ⟨U, π, hUo, hUne, hUW, hleaf, hfol⟩ := exists_common_path_real C hC hW hne hdiag
  obtain ⟨hinjA, hinjB⟩ := injOn_aliceMsgs_bobMsgs_real hC π hleaf hfol
    (fun x hx y hy hxy ↦ hfool x (hUW hx) y (hUW hy) hxy)
  have hs : n ≤ π.aliceCount := by
    by_contra hlt
    exact not_injOn_mvPolynomial_real (Nat.lt_of_not_ge hlt) hUo hUne π.aliceMsgs hinjA
  have ht : n ≤ π.bobCount := by
    by_contra hlt
    exact not_injOn_mvPolynomial_real (Nat.lt_of_not_ge hlt) hUo hUne π.bobMsgs hinjB
  have htot : 2 * n ≤ C.cost := by
    have := π.aliceCount_add_bobCount_le_cost
    omega
  exact_mod_cast htot

/-- General open-diagonal fooling-set lower bound over $\mathbb{C}$. -/
private theorem two_mul_n_le_dccComplex_of_open_diag {n : ℕ}
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) (hne : W.Nonempty)
    (hdiag : ∀ x ∈ W, (x, x) ∈ S)
    (hfool : ∀ x ∈ W, ∀ y ∈ W, (x, y) ∈ S → x = y) :
    (2 * n : ℕ∞) ≤ dccComplex S := by
  refine le_iInf₂ fun C hC ↦ ?_
  obtain ⟨U, π, hUo, hUne, hUW, hleaf, hfol⟩ := exists_common_path_complex C hC hW hne hdiag
  obtain ⟨hinjA, hinjB⟩ := injOn_aliceMsgs_bobMsgs_complex hC π hleaf hfol
    (fun x hx y hy hxy ↦ hfool x (hUW hx) y (hUW hy) hxy)
  have hs : n ≤ π.aliceCount := by
    by_contra hlt
    exact not_injOn_mvPolynomial_complex (Nat.lt_of_not_ge hlt) hUo hUne π.aliceMsgs hinjA
  have ht : n ≤ π.bobCount := by
    by_contra hlt
    exact not_injOn_mvPolynomial_complex (Nat.lt_of_not_ge hlt) hUo hUne π.bobMsgs hinjB
  have htot : 2 * n ≤ C.cost := by
    have := π.aliceCount_add_bobCount_le_cost
    omega
  exact_mod_cast htot

/-- **Theorem 1.3 over $\mathbb{R}$ (`thm:deterministic-equality` / `thm:EQ-lbd`,
`main.tex:221-227, 763-774`)**: for every $n$, $\mathrm{DCC}_{\mathbb{R}}(V(X - Y)) = 2n$. -/
theorem dccReal_exactEqualitySet (n : ℕ) :
    dccReal (exactEqualitySet ℝ n) = 2 * n := by
  refine le_antisymm (dccReal_exactEqualitySet_le n) ?_
  exact two_mul_n_le_dccReal_of_open_diag isOpen_univ ⟨fun _ ↦ 0, mem_univ _⟩
    (fun _ _ ↦ rfl) (fun _ _ _ _ h ↦ h)

/-- Over $\mathbb{R}$, $V(\mathsf{EQ}_n) = V(X - Y)$ (`main.tex:494`), so
$\mathrm{DCC}_{\mathbb{R}}(V(\mathsf{EQ}_n)) = 2n$. -/
theorem dccReal_zeroSetXY_eqPoly (n : ℕ) :
    dccReal (zeroSetXY (eqPoly ℝ n)) = 2 * n := by
  have hset : zeroSetXY (eqPoly ℝ n) = exactEqualitySet ℝ n := by
    ext ⟨x, y⟩
    simp only [mem_zeroSetXY, evalXY_eqPoly, mem_exactEqualitySet]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
    have hi : (x i - y i) ^ 2 ≤ ∑ j : Fin n, (x j - y j) ^ 2 :=
      Finset.single_le_sum (f :=
        fun j : Fin n ↦ (x j - y j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (x i - y i)]
  rw [hset, dccReal_exactEqualitySet]

/-- **Theorem 1.3 over $\mathbb{C}$ (`thm:deterministic-equality` / `thm:EQ-lbd`,
`main.tex:221-227, 763-774`)**: for every $n$, $\mathrm{DCC}_{\mathbb{C}}(V(X - Y)) = 2n$. -/
theorem dccComplex_exactEqualitySet (n : ℕ) :
    dccComplex (exactEqualitySet ℂ n) = 2 * n := by
  refine le_antisymm (dccField_exactEqualitySet_le n) ?_
  exact two_mul_n_le_dccComplex_of_open_diag isOpen_univ ⟨fun _ ↦ 0, mem_univ _⟩
    (fun _ _ ↦ rfl) (fun _ _ _ _ h ↦ h)

/-- **Theorem 3.5 over $\mathbb{R}$ (`thm:deterministic-unordered-equality`,
`main.tex:778-799`)**: for every $n$, $\mathrm{DCC}_{\mathbb{R}}(V(\mathsf{UEQ}_n)) = 2n$. -/
theorem dccReal_unorderedEqualitySet (n : ℕ) :
    dccReal (unorderedEqualitySet ℝ n) = 2 * n := by
  refine le_antisymm
    ((dccReal_unorderedEqualitySet_le n).trans_eq (dccReal_exactEqualitySet n)) ?_
  let W : Set (Fin n → ℝ) := Set.pi Set.univ fun i : Fin n ↦ Metric.ball (i.1 : ℝ) (1 / 3)
  have hW_open : IsOpen W := isOpen_set_pi Set.finite_univ (fun _ _ ↦ Metric.isOpen_ball)
  have hW_ne : W.Nonempty := ⟨fun i ↦ (i.1 : ℝ), fun i _ ↦ Metric.mem_ball_self (by norm_num)⟩
  refine two_mul_n_le_dccReal_of_open_diag hW_open hW_ne
    (fun x _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl⟩) (fun x hx y hy ⟨σ, hσ⟩ ↦ ?_)
  dsimp only at hσ
  ext i
  have hxi : |x i - (i.1 : ℝ)| < 1 / 3 := by
    simpa [Real.dist_eq] using hx i (mem_univ i)
  have hyσ : |y (σ i) - ((σ i).1 : ℝ)| < 1 / 3 := by
    simpa [Real.dist_eq] using hy (σ i) (mem_univ (σ i))
  have hdiff : |((i.1 : ℝ) - ((σ i).1 : ℝ))| < 2 / 3 := by
    have hx' := abs_lt.mp hxi
    have hy' := abs_lt.mp hyσ
    have hxy := hσ i
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hi_eq : i = σ i := by
    by_contra hne
    have hne_val : i.1 ≠ (σ i).1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have h1 : (i.1 : ℝ) + 1 ≤ ((σ i).1 : ℝ) := by exact_mod_cast hlt
      linarith [abs_lt.mp hdiff]
    · have h1 : ((σ i).1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      linarith [abs_lt.mp hdiff]
  rw [hσ i, ← hi_eq]

/-- **Theorem 3.5 over $\mathbb{C}$ (`thm:deterministic-unordered-equality`,
`main.tex:778-799`)**: for every $n$, $\mathrm{DCC}_{\mathbb{C}}(V(\mathsf{UEQ}_n)) = 2n$. -/
theorem dccComplex_unorderedEqualitySet (n : ℕ) :
    dccComplex (unorderedEqualitySet ℂ n) = 2 * n := by
  refine le_antisymm
    ((dccField_unorderedEqualitySet_le ℂ n).trans_eq (dccComplex_exactEqualitySet n)) ?_
  let W : Set (Fin n → ℂ) := Set.pi Set.univ fun i : Fin n ↦ Metric.ball (i.1 : ℂ) (1 / 3)
  have hW_open : IsOpen W := isOpen_set_pi Set.finite_univ (fun _ _ ↦ Metric.isOpen_ball)
  have hW_ne : W.Nonempty := ⟨fun i ↦ (i.1 : ℂ), fun i _ ↦ Metric.mem_ball_self (by norm_num)⟩
  refine two_mul_n_le_dccComplex_of_open_diag hW_open hW_ne
    (fun x _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl⟩) (fun x hx y hy ⟨σ, hσ⟩ ↦ ?_)
  dsimp only at hσ
  ext i
  have hxi : dist (x i) (i.1 : ℂ) < 1 / 3 := hx i (mem_univ i)
  have hyσ : dist (y (σ i)) ((σ i).1 : ℂ) < 1 / 3 := hy (σ i) (mem_univ (σ i))
  have hdist : dist (i.1 : ℂ) ((σ i).1 : ℂ) < 2 / 3 := by
    calc dist (i.1 : ℂ) ((σ i).1 : ℂ)
        ≤ dist (i.1 : ℂ) (x i) + dist (x i) ((σ i).1 : ℂ) := dist_triangle _ _ _
      _ = dist (x i) (i.1 : ℂ) + dist (y (σ i)) ((σ i).1 : ℂ) := by rw [dist_comm, hσ i]
      _ < 1 / 3 + 1 / 3 := add_lt_add hxi hyσ
      _ = 2 / 3 := by norm_num
  have hre : |(i.1 : ℝ) - ((σ i).1 : ℝ)| < 2 / 3 := by
    have : |(i.1 : ℝ) - ((σ i).1 : ℝ)| = dist (i.1 : ℂ) ((σ i).1 : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, Complex.dist_eq,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hi_eq : i = σ i := by
    by_contra hne
    have hne_val : i.1 ≠ (σ i).1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have h1 : (i.1 : ℝ) + 1 ≤ ((σ i).1 : ℝ) := by exact_mod_cast hlt
      linarith [abs_lt.mp hre]
    · have h1 : ((σ i).1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      linarith [abs_lt.mp hre]
  rw [hσ i, ← hi_eq]

/-! ### Observation 3.6, Theorem 3.7, Proposition 3.8, Theorem 3.9, and Theorem 1.2 (§3.3) -/

private theorem pad_exactEq_preimage_sparseDiff {F : Type*} [CommRing F] [Nontrivial F]
    (n k : ℕ) :
    let φX : Fin (n + k) → MvPolynomial (Fin n) F :=
      fun idx ↦ if h : idx.1 < n then MvPolynomial.X ⟨idx.1, h⟩ else 1
    let φY : Fin (n + k) → MvPolynomial (Fin n) F :=
      fun idx ↦ if h : idx.1 < n then MvPolynomial.X ⟨idx.1, h⟩ else 0
    exactEqualitySet F n = evalPolyPair φX φY ⁻¹' sparseDiffSet F (n + k) k := by
  classical
  intro φX φY
  ext ⟨x, y⟩
  simp only [mem_exactEqualitySet, mem_preimage, mem_sparseDiffSet_iff, evalPolyPair_fst,
    evalPolyPair_snd]
  let tailSet : Finset (Fin (n + k)) := Finset.univ.filter (fun idx : Fin (n + k) ↦ ¬ idx.1 < n)
  have htail_card : tailSet.card = k := by
    let eTail : Fin k ≃ {idx : Fin (n + k) // ¬ idx.1 < n} :=
      { toFun := fun j ↦ ⟨⟨n + j.1, by omega⟩, by dsimp; omega⟩
        invFun := fun idx ↦ ⟨idx.1.1 - n, by omega⟩
        left_inv := fun j ↦ by ext; dsimp; omega
        right_inv := fun idx ↦ by ext; dsimp; omega }
    calc tailSet.card = Fintype.card {idx : Fin (n + k) // idx ∈ tailSet} :=
          (Fintype.card_coe tailSet).symm
      _ = Fintype.card {idx : Fin (n + k) // ¬ idx.1 < n} := by
          refine Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ ?_)
          simp [tailSet]
      _ = Fintype.card (Fin k) := Fintype.card_congr eTail.symm
      _ = k := Fintype.card_fin k
  refine ⟨fun hxy ↦ ⟨tailSet, htail_card.le, fun idx hne ↦ ?_⟩, fun ⟨T, hT_card, hT_mem⟩ ↦ ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ idx, fun hlt ↦ hne ?_⟩
    simp [φX, φY, hlt, hxy]
  · have htail_sub : tailSet ⊆ T := by
      intro idx hidx
      rw [Finset.mem_filter] at hidx
      apply hT_mem idx
      simp [φX, φY, hidx.2]
    have hT_eq : T = tailSet :=
      (Finset.eq_of_subset_of_card_le htail_sub (hT_card.trans_eq htail_card.symm)).symm
    ext i
    by_contra hne
    have hmem : (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)⟩ : Fin (n + k)) ∈ T := by
      apply hT_mem ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)⟩
      simp [φX, φY, i.isLt, hne]
    have hmem' : (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)⟩ : Fin (n + k)) ∈
        tailSet := hT_eq ▸ hmem
    exact (Finset.mem_filter.mp hmem').2 i.isLt

/-- **Observation 3.6 (`thm:equality-to-sparse-difference`, over $\mathbb{R}`,
`main.tex:814-844`)**: for all $n, k$, $\mathrm{DCC}_{\mathbb{R}}(V(X - Y)) \le
\mathrm{DCC}_{\mathbb{R}}(V(\mathsf{SD}_{n+k,k}))$ and $\mathrm{PCC}_{\mathbb{R}}(V(X - Y)) \le
\mathrm{PCC}_{\mathbb{R}}(V(\mathsf{SD}_{n+k,k}))$. -/
theorem equality_le_sparseDiff_real (n k : ℕ) :
    dccReal (exactEqualitySet ℝ n) ≤ dccReal (sparseDiffSet ℝ (n + k) k) ∧
      pccReal (exactEqualitySet ℝ n) ≤ pccReal (sparseDiffSet ℝ (n + k) k) := by
  have hpre := pad_exactEq_preimage_sparseDiff (F := ℝ) n k
  exact ⟨hpre ▸ dccReal_preimage_le _ _ _, hpre ▸ pccReal_preimage_le _ _ _⟩

/-- **Observation 3.6 (`thm:equality-to-sparse-difference`, over any field $F$,
`main.tex:814-844`)**. -/
theorem equality_le_sparseDiff_field (F : Type*) [Field F] (n k : ℕ) :
    dccField (exactEqualitySet F n) ≤ dccField (sparseDiffSet F (n + k) k) ∧
      pccField (exactEqualitySet F n) ≤ pccField (sparseDiffSet F (n + k) k) := by
  have hpre := pad_exactEq_preimage_sparseDiff (F := F) n k
  exact ⟨hpre ▸ dccField_preimage_le _ _ _, hpre ▸ pccField_preimage_le _ _ _⟩

/-- **Theorem 3.7 over $\mathbb{R}$ (`thm:deterministic-sparse-difference`,
`main.tex:848-865`)**: for $1 \le k \le n$, $\mathrm{DCC}_{\mathbb{R}}(V(\mathsf{SD}_{n,k})) \ge
2(n - k)$. -/
theorem dccReal_sparseDiffSet_ge {n k : ℕ} (hkn : k ≤ n) :
    (2 * (n - k) : ℕ∞) ≤ dccReal (sparseDiffSet ℝ n k) := by
  have heq : (n - k) + k = n := Nat.sub_add_cancel hkn
  calc (2 * (n - k) : ℕ∞)
      = dccReal (exactEqualitySet ℝ (n - k)) := (dccReal_exactEqualitySet (n - k)).symm
    _ ≤ dccReal (sparseDiffSet ℝ ((n - k) + k) k) := (equality_le_sparseDiff_real (n - k) k).1
    _ = dccReal (sparseDiffSet ℝ n k) := by rw [heq]

/-- **Theorem 3.7 over $\mathbb{C}$ (`thm:deterministic-sparse-difference`,
`main.tex:848-865`)**: for $1 \le k \le n$, $\mathrm{DCC}_{\mathbb{C}}(V(\mathsf{SD}_{n,k})) \ge
2(n - k)$. -/
theorem dccComplex_sparseDiffSet_ge {n k : ℕ} (hkn : k ≤ n) :
    (2 * (n - k) : ℕ∞) ≤ dccComplex (sparseDiffSet ℂ n k) := by
  have heq : (n - k) + k = n := Nat.sub_add_cancel hkn
  calc (2 * (n - k) : ℕ∞)
      = dccComplex (exactEqualitySet ℂ (n - k)) := (dccComplex_exactEqualitySet (n - k)).symm
    _ ≤ dccComplex (sparseDiffSet ℂ ((n - k) + k) k) :=
        (equality_le_sparseDiff_field ℂ (n - k) k).1
    _ = dccComplex (sparseDiffSet ℂ n k) := by rw [heq]

/-- **Proposition 3.8 (`prop:kayal-evaluation-criterion`, Kayal 2011 Claim 7,
`main.tex:870-883`)**: recalled directly from
`PaperLib.Matrix.det_polyEvalMatrix_ne_zero_iff_linearIndependent`. -/
theorem kayal_evaluation_criterion {F : Type*} [Field F] {ℓ : ℕ} (f : Fin ℓ → Polynomial F) :
    (PaperLib.Matrix.polyEvalMatrix f).det ≠ 0 ↔ LinearIndependent F f :=
  PaperLib.Matrix.det_polyEvalMatrix_ne_zero_iff_linearIndependent f

private theorem exists_superset_card_eq_univ {n : ℕ} (T : Finset (Fin n)) {k : ℕ}
    (hTk : T.card ≤ k) (hkn : k ≤ n) :
    ∃ S : Finset (Fin n), T ⊆ S ∧ S.card = k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hTk
  clear hTk
  induction d with
  | zero => exact ⟨T, Subset.rfl, by simp⟩
  | succ d ih =>
    obtain ⟨S', hTS', hS'_card⟩ := ih (by omega)
    have hlt : S'.card < (Finset.univ : Finset (Fin n)).card := by simp [hS'_card]; omega
    obtain ⟨x, _, hxS'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨insert x S', hTS'.trans (Finset.subset_insert x S'),
      by rw [Finset.card_insert_of_notMem hxS', hS'_card]; omega⟩

private theorem totalDegree_finset_sum_le {F σ : Type*} [CommSemiring F] {ι : Type*}
    (s : Finset ι) (g : ι → MvPolynomial σ F) (d : ℕ)
    (hg : ∀ a ∈ s, (g a).totalDegree ≤ d) :
    (∑ a ∈ s, g a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))))

private theorem totalDegree_finset_prod_le {F σ : Type*} [CommSemiring F] {ι : Type*}
    (s : Finset ι) (g : ι → MvPolynomial σ F) :
    (∏ a ∈ s, g a).totalDegree ≤ ∑ a ∈ s, (g a).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Recursive helper sending `r` polynomials `msg j` (`j = m - r .. m - 1`) for speaker `sp` and
continuing with `cont`. -/
private noncomputable def sendMsgsField {F : Type*} [CommSemiring F] {n : ℕ}
    (sp : Party) {total : ℕ} (msgs : Fin total → MvPolynomial (Fin n) F) :
    ∀ (r pref : ℕ), (hr : r ≤ total) → ZeroTestProtocolTree F n (pref + r) →
      ZeroTestProtocolTree F n pref
  | 0, _, _, cont => cont
  | r + 1, pref, hr, cont =>
    have hidx : total - (r + 1) < total := by omega
    let sub := sendMsgsField sp msgs r (pref + 1) (by omega)
      (Nat.add_right_comm pref r 1 ▸ cont)
    .node sp (msgs ⟨total - (r + 1), hidx⟩) 0 sub sub

private theorem cost_sendMsgsField {F : Type*} [CommSemiring F] {n : ℕ}
    (sp : Party) {total : ℕ} (msgs : Fin total → MvPolynomial (Fin n) F) :
    ∀ (r pref : ℕ) (hr : r ≤ total) (cont : ZeroTestProtocolTree F n (pref + r)),
      (sendMsgsField sp msgs r pref hr cont).cost = r + cont.cost
  | 0, _, _, cont => by simp [sendMsgsField]
  | r + 1, pref, hr, cont => by
    simp only [sendMsgsField, ZeroTestProtocolTree.cost_node, max_self,
      cost_sendMsgsField sp msgs r (pref + 1) (Nat.le_of_succ_le hr) _,
      ZeroTestProtocolTree.cost_eqRec (Nat.add_right_comm pref r 1) cont]
    omega

private theorem evalFrom_sendMsgsField {F : Type*} [CommSemiring F] {n : ℕ}
    (sp : Party) {total : ℕ} (msgs : Fin total → MvPolynomial (Fin n) F) :
    ∀ (r pref : ℕ) (hr : r ≤ total) (cont : ZeroTestProtocolTree F n (pref + r))
      (tr : Fin pref → F) (u : (Fin n → F) × (Fin n → F)),
      (sendMsgsField sp msgs r pref hr cont).evalFrom tr u =
        cont.evalFrom
          (fun idx : Fin (pref + r) ↦
            if h : idx.1 < pref then tr ⟨idx.1, h⟩
            else
              let m := msgs ⟨total - r + (idx.1 - pref), by omega⟩
              match sp with
              | .alice => MvPolynomial.eval u.1 m
              | .bob => MvPolynomial.eval u.2 m) u
  | 0, pref, _, cont, tr, u => by
    simp only [sendMsgsField]
    congr 1; ext ⟨i, hi⟩; simp [hi]
  | r + 1, pref, hr, cont, tr, u => by
    simp only [sendMsgsField, ZeroTestProtocolTree.evalFrom_node, map_zero, ↓reduceIte]
    rw [evalFrom_sendMsgsField sp msgs r (pref + 1) (Nat.le_of_succ_le hr),
      ZeroTestProtocolTree.evalFrom_eqRec (Nat.add_right_comm pref r 1) cont]
    congr 1; ext ⟨i, hi⟩
    simp only [Function.comp_apply, Fin.cast_mk]
    by_cases hip : i < pref
    · have hip1 : i < pref + 1 := by omega
      simp [hip, hip1, Fin.snoc]
    · by_cases hi_eq : i = pref
      · subst hi_eq; cases sp <;> simp [Fin.snoc]
      · have hnot1 : ¬ i < pref + 1 := by omega
        simp only [hip, hnot1, ↓reduceDIte]
        have hidx_eq :
            (⟨total - (r + 1) + (i - pref), by omega⟩ : Fin total) =
              ⟨total - r + (i - (pref + 1)), by omega⟩ := by
          ext; dsimp; omega
        rw [hidx_eq]

/-- **Theorem 3.9 (`thm:probabilistic-sparse-difference`, over any infinite field $F$,
`main.tex:888-993`)**: for $1 \le n$ and $1 \le k \le n$,
$\mathrm{PCC}_F(V(\mathsf{SD}_{n,k})) \le 2k + 2$. -/
theorem pccField_sparseDiffSet_le {F : Type*} [Field F] [Infinite F]
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    pccField (sparseDiffSet F n k) ≤ 2 * k + 2 := by
  classical
  let subs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsubs_card : subs.card = Nat.choose n k := by
    simp [subs]
  have hchoose_pos : 1 ≤ Nat.choose n k := Nat.choose_pos hkn
  let D : ℕ := (k + 1) * n * Nat.choose n k
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by omega) hn) hchoose_pos
  let A : Finset F := (Finset.range (3 * D)).map (Infinite.natEmbedding F)
  have hA_card : A.card = 3 * D := by simp [A]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let Grid : Finset (Fin (k + 1) → F) := Fintype.piFinset fun _ : Fin (k + 1) ↦ A
  have hGrid_card : Grid.card = A.card ^ (k + 1) := by
    simp [Grid]
  have hGrid_ne : Grid.Nonempty := by
    rw [← Finset.card_pos, hGrid_card]
    exact pow_pos (by omega) (k + 1)
  -- Enumerate each `S ∈ subs` via an equivalence `Fin k ≃ S`.
  let enumSub (S : {S : Finset (Fin n) // S ∈ subs}) : Fin k ≃ S.1 :=
    have hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard]))
  -- Build protocol `T α` of cost `2k + 2` for each `α : Fin (k + 1) → F`.
  let qEvalPoly (α : Fin (k + 1) → F) (r : Fin (k + 1)) : MvPolynomial (Fin n) F :=
    ∑ i : Fin n, MvPolynomial.C ((α r) ^ i.1) * MvPolynomial.X i
  let diffTrVar (r : Fin (k + 1)) : MvPolynomial (Fin (0 + (k + 1) + k + 1)) F :=
    MvPolynomial.X ⟨r.1, by omega⟩ -
      MvPolynomial.X (if r.1 = 0 then Fin.last (0 + (k + 1) + k)
        else ⟨(k + 1) + (r.1 - 1), by have := r.isLt; omega⟩)
  let matTest (α : Fin (k + 1) → F) (S : {S : Finset (Fin n) // S ∈ subs}) :
      _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin (0 + (k + 1) + k + 1)) F) :=
    _root_.Matrix.of fun r c ↦
      if hc : c.1 < k then
        MvPolynomial.C ((α r) ^ (((enumSub S ⟨c.1, hc⟩ : S.1) : Fin n) : ℕ))
      else diffTrVar r
  let P_test (α : Fin (k + 1) → F) : MvPolynomial (Fin (0 + (k + 1) + k + 1)) F :=
    ∏ S ∈ subs.attach, (matTest α S).det
  let T (α : Fin (k + 1) → F) : ZeroTestDetProtocol F n :=
    sendMsgsField .alice (qEvalPoly α) (k + 1) 0 le_rfl
      (sendMsgsField .bob (qEvalPoly α) k (0 + (k + 1)) (by omega)
        (.node .bob (qEvalPoly α 0) (P_test α) (.leaf true) (.leaf false)))
  have hT_cost (α : Fin (k + 1) → F) : (T α).cost ≤ 2 * k + 2 := by
    simp only [T, cost_sendMsgsField, ZeroTestProtocolTree.cost_node,
      ZeroTestProtocolTree.cost_leaf, max_self]
    omega
  -- Relate `(T α).eval u` to Kayal's `polyEvalMatrix` polynomial `P_poly u` evaluated at `α`.
  let qDiff (u : (Fin n → F) × (Fin n → F)) : Polynomial F :=
    ∑ i : Fin n, Polynomial.C (u.1 i - u.2 i) * Polynomial.X ^ i.1
  let fTuple (u : (Fin n → F) × (Fin n → F)) (S : {S : Finset (Fin n) // S ∈ subs}) :
      Fin (k + 1) → Polynomial F :=
    fun c ↦
      if hc : c.1 < k then
        Polynomial.X ^ (((enumSub S ⟨c.1, hc⟩ : S.1) : Fin n) : ℕ)
      else qDiff u
  let P_poly (u : (Fin n → F) × (Fin n → F)) : MvPolynomial (Fin (k + 1)) F :=
    ∏ S ∈ subs.attach, (PaperLib.Matrix.polyEvalMatrix (fTuple u S)).det
  have hT_iff (α : Fin (k + 1) → F) (u : (Fin n → F) × (Fin n → F)) :
      ((T α).eval u = true) ↔ MvPolynomial.eval α (P_poly u) = 0 := by
    rw [ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ (Fin.elim0 : Fin 0 → F)]
    simp only [T, evalFrom_sendMsgsField,
      ZeroTestProtocolTree.evalFrom_node, ZeroTestProtocolTree.evalFrom_leaf]
    set trFinal : Fin (0 + (k + 1) + k + 1) → F := Fin.snoc _ _
    have hdiff_r (r : Fin (k + 1)) :
        MvPolynomial.eval trFinal (diffTrVar r) = (qDiff u).eval (α r) := by
      have ha_r : trFinal ⟨r.1, by omega⟩ = MvPolynomial.eval u.1 (qEvalPoly α r) := by
        have h1 : r.1 < 0 + (k + 1) + k := by have := r.isLt; omega
        have h2 : r.1 < 0 + (k + 1) := by have := r.isLt; omega
        have h3 : ¬ r.1 < 0 := by omega
        simp only [trFinal, Fin.snoc, h1, ↓reduceDIte, Fin.castLT_mk, h2, h3]
        exact congrArg (fun idx ↦ MvPolynomial.eval u.1 (qEvalPoly α idx))
          (Fin.ext (by dsimp; omega))
      have hb_r :
          trFinal (if r.1 = 0 then Fin.last (0 + (k + 1) + k)
            else ⟨(k + 1) + (r.1 - 1), by have := r.isLt; omega⟩) =
            MvPolynomial.eval u.2 (qEvalPoly α r) := by
        by_cases hr0 : r.1 = 0
        · have hr_eq : r = 0 := Fin.ext hr0
          subst hr_eq
          simp [trFinal]
        · have h1 : (k + 1) + (r.1 - 1) < 0 + (k + 1) + k := by have := r.isLt; omega
          have h2 : ¬ (k + 1) + (r.1 - 1) < 0 + (k + 1) := by omega
          simp only [hr0, ↓reduceIte, trFinal, Fin.snoc, h1, ↓reduceDIte, Fin.castLT_mk, h2]
          exact congrArg (fun idx ↦ MvPolynomial.eval u.2 (qEvalPoly α idx))
            (Fin.ext (by dsimp; omega))
      have hqDiff_eval : (qDiff u).eval (α r) = ∑ i : Fin n, (u.1 i - u.2 i) * (α r) ^ i.1 := by
        rw [← Polynomial.coe_evalRingHom]
        simp [qDiff, map_sum, map_mul, map_pow]
      rw [hqDiff_eval]
      simp only [diffTrVar, map_sub, MvPolynomial.eval_X, ha_r, hb_r, qEvalPoly,
        map_sum, map_mul, MvPolynomial.eval_C, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hP_eq : MvPolynomial.eval trFinal (P_test α) = MvPolynomial.eval α (P_poly u) := by
      simp only [P_test, P_poly, map_prod]
      refine Finset.prod_congr rfl fun S _ ↦ ?_
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      refine _root_.Matrix.ext fun r c ↦ ?_
      simp only [RingHom.mapMatrix_apply, _root_.Matrix.map_apply, matTest, _root_.Matrix.of_apply,
        PaperLib.Matrix.polyEvalMatrix_apply, fTuple]
      split_ifs with hc
      · simp [Polynomial.aeval_X_pow]
      · rw [hdiff_r r]
        have haev :
            MvPolynomial.eval α (Polynomial.aeval (MvPolynomial.X r) (qDiff u)) =
              (qDiff u).eval (α r) := by
          rw [← MvPolynomial.aeval_eq_eval,
            ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval α) (MvPolynomial.X r) (qDiff u),
            MvPolynomial.aeval_X, Polynomial.aeval_def, Algebra.algebraMap_self,
            Polynomial.eval₂_id]
        exact haev.symm
    rw [hP_eq]
    by_cases hz : MvPolynomial.eval α (P_poly u) = 0 <;> simp [hz]
  refine pccField_le_of_uniform Grid hGrid_ne T (fun α _ ↦ hT_cost α) fun u ↦ ?_
  have hfilt_eq :
      @Finset.filter _ (fun α ↦ ((T α).eval u = true ↔ u ∈ sparseDiffSet F n k))
        (Classical.decPred _) Grid =
      Grid.filter (fun α ↦ ((T α).eval u = true ↔ u ∈ sparseDiffSet F n k)) := by
    congr
  rw [hfilt_eq]
  by_cases hu : u ∈ sparseDiffSet F n k
  · -- When `u ∈ sparseDiffSet F n k`, some `S₀ ∈ subs` contains all differing indices, so
    -- `fTuple u S₀` is linearly dependent and `P_poly u = 0`.
    have hu_mem : u ∈ sparseDiffSet F n k := hu
    obtain ⟨T₀, hT₀_card, hT₀_sub⟩ := hu
    obtain ⟨S₀, hT₀_S₀, hS₀_card⟩ := exists_superset_card_eq_univ T₀ hT₀_card hkn
    have hS₀_mem : S₀ ∈ subs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S₀, hS₀_card⟩
    let S₀_att : {S : Finset (Fin n) // S ∈ subs} := ⟨S₀, hS₀_mem⟩
    have hdep : ¬ LinearIndependent F (fTuple u S₀_att) := by
      intro hlin
      -- Express `qDiff u` as a linear combination of `{X ^ s | s ∈ S₀}`!
      let coeffFn : Fin (k + 1) → F := fun c ↦
        if hc : c.1 < k then
          let s : Fin n := (enumSub S₀_att ⟨c.1, hc⟩).1
          u.1 s - u.2 s
        else -1
      have hrel : ∑ c : Fin (k + 1), coeffFn c • fTuple u S₀_att c = 0 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : coeffFn (Fin.last k) • fTuple u S₀_att (Fin.last k) = -qDiff u := by
          simp [coeffFn, fTuple]
        rw [hlast]
        have hsum_k :
            (∑ c : Fin k, coeffFn c.castSucc • fTuple u S₀_att c.castSucc) = qDiff u := by
          have hbij :
              (∑ c : Fin k, coeffFn c.castSucc • fTuple u S₀_att c.castSucc) =
                ∑ s ∈ S₀.attach, Polynomial.C (u.1 s.1 - u.2 s.1) * Polynomial.X ^ s.1.1 := by
            refine Fintype.sum_equiv (enumSub S₀_att) _ _ fun c ↦ ?_
            simp [coeffFn, fTuple, Polynomial.smul_eq_C_mul]
          rw [hbij, Finset.sum_attach S₀
            (fun i ↦ Polynomial.C (u.1 i - u.2 i) * Polynomial.X ^ i.1)]
          dsimp [qDiff]
          refine Finset.sum_subset (Finset.subset_univ S₀) fun i _ hiS₀ ↦ ?_
          have h_eq : u.1 i = u.2 i := by
            by_contra hne
            exact hiS₀ (hT₀_S₀ (hT₀_sub i hne))
          simp [h_eq]
        rw [hsum_k, add_neg_cancel]
      have hlast0 := Fintype.linearIndependent_iff.mp hlin coeffFn hrel (Fin.last k)
      simp [coeffFn] at hlast0
    have hdet0 : (PaperLib.Matrix.polyEvalMatrix (fTuple u S₀_att)).det = 0 := by
      by_contra hne
      exact hdep ((kayal_evaluation_criterion (fTuple u S₀_att)).mp hne)
    have hP0 : P_poly u = 0 :=
      Finset.prod_eq_zero (Finset.mem_attach subs S₀_att) hdet0
    have hall : Grid.filter (fun α ↦ ((T α).eval u = true ↔ u ∈ sparseDiffSet F n k)) = Grid := by
      rw [Finset.filter_eq_self]
      intro α _
      rw [iff_true_right hu_mem, hT_iff, hP0, map_zero]
    rw [hall]
    have : (0 : ℝ) ≤ (Grid.card : ℝ) := Nat.cast_nonneg _
    linarith
  · -- When `u ∉ sparseDiffSet F n k`, for every `S ∈ subs` there is `i₀ ∉ S` with
    -- `u.1 i₀ ≠ u.2 i₀`, so `fTuple u S` is linearly independent, `P_poly u ≠ 0`, and
    -- `totalDegree ≤ D`.
    have hP_ne : P_poly u ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro S _
      rw [kayal_evaluation_criterion]
      have hnot_sub : ¬ (∀ i : Fin n, u.1 i ≠ u.2 i → i ∈ S.1) := by
        intro hall_in
        exact hu ⟨S.1, (Finset.mem_powersetCard.mp S.2).2.le, hall_in⟩
      push Not at hnot_sub
      obtain ⟨i₀, hi₀_ne, hi₀_not⟩ := hnot_sub
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hq_coeff (m : ℕ) :
          (qDiff u).coeff m = if h : m < n then u.1 ⟨m, h⟩ - u.2 ⟨m, h⟩ else 0 := by
        simp only [qDiff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hm : m < n
        · simp only [hm, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro j _ hjm
            have hne_v : m ≠ j.1 := fun heq ↦ hjm (Fin.ext heq.symm)
            simp [hne_v]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hm, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne_v : m ≠ j.1 := by omega
          simp [hne_v]
      -- Extract `g (Fin.last k) = 0` from coefficient `i₀.1`.
      have hlast0 : g (Fin.last k) = 0 := by
        have hc := congrArg (fun P : Polynomial F ↦ P.coeff i₀.1) hg
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Fin.sum_univ_castSucc] at hc
        have hfirst0 :
            (∑ c : Fin k, (g c.castSucc • fTuple u S c.castSucc).coeff i₀.1) = 0 := by
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hs_ne : ((enumSub S c : S.1) : Fin n).1 ≠ i₀.1 := by
            intro heq
            exact hi₀_not (Fin.ext heq ▸ (enumSub S c).2)
          simp [fTuple, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            hs_ne.symm]
        rw [hfirst0, zero_add] at hc
        simp only [fTuple, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Polynomial.smul_eq_C_mul,
          Polynomial.coeff_C_mul, hq_coeff, i₀.isLt] at hc
        exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hi₀_ne)
      intro c
      by_cases hck : c.1 < k
      · let c₀ : Fin k := ⟨c.1, hck⟩
        let s₀ : Fin n := (enumSub S c₀).1
        have hc := congrArg (fun P : Polynomial F ↦ P.coeff s₀.1) hg
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Fin.sum_univ_castSucc] at hc
        have hlast_term : (g (Fin.last k) • fTuple u S (Fin.last k)).coeff s₀.1 = 0 := by
          rw [hlast0, zero_smul, Polynomial.coeff_zero]
        rw [hlast_term, add_zero, Finset.sum_eq_single c₀] at hc
        · simp only [fTuple, Fin.val_castSucc, c₀.isLt, ↓reduceDIte, Polynomial.smul_eq_C_mul,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, s₀] at hc
          have hc_eq : c = c₀.castSucc := Fin.ext rfl
          rw [hc_eq]
          simpa using hc
        · intro c' _ hc'
          have hne_s : ((enumSub S c' : S.1) : Fin n).1 ≠ s₀.1 := by
            intro heq
            apply hc'
            exact (enumSub S).injective (Subtype.ext (Fin.ext heq))
          simp [fTuple, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            s₀, hne_s.symm]
        · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
      · have hc_eq : c = Fin.last k := Fin.ext (by have := c.isLt; simp [Fin.val_last]; omega)
        rw [hc_eq]; exact hlast0
    -- Bound `(P_poly u).totalDegree ≤ D`.
    have hP_deg : (P_poly u).totalDegree ≤ D := by
      have hentry_deg (S : {S : Finset (Fin n) // S ∈ subs}) (r c : Fin (k + 1)) :
          (PaperLib.Matrix.polyEvalMatrix (fTuple u S) r c).totalDegree ≤ n := by
        rw [PaperLib.Matrix.polyEvalMatrix_apply]
        dsimp [fTuple]
        split_ifs with hc
        · rw [Polynomial.aeval_X_pow]
          calc (MvPolynomial.X r ^ (((enumSub S ⟨c.1, hc⟩ : S.1) : Fin n) : ℕ)).totalDegree
              ≤ (((enumSub S ⟨c.1, hc⟩ : S.1) : Fin n) : ℕ) *
                  (MvPolynomial.X r : MvPolynomial (Fin (k + 1)) F).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
            _ = (((enumSub S ⟨c.1, hc⟩ : S.1) : Fin n) : ℕ) * 1 := by
                rw [MvPolynomial.totalDegree_X]
            _ ≤ n := by have := ((enumSub S ⟨c.1, hc⟩ : S.1) : Fin n).isLt; omega
        · simp only [qDiff, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          refine totalDegree_finset_sum_le Finset.univ _ n fun i _ ↦ ?_
          rw [← MvPolynomial.C_mul']
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_pow _ _).trans
            (by rw [MvPolynomial.totalDegree_X]; omega)
      have hdet_deg (S : {S : Finset (Fin n) // S ∈ subs}) :
          (PaperLib.Matrix.polyEvalMatrix (fTuple u S)).det.totalDegree ≤ (k + 1) * n := by
        rw [_root_.Matrix.det_apply]
        refine totalDegree_finset_sum_le Finset.univ _ ((k + 1) * n) fun σ _ ↦ ?_
        let Pσ : MvPolynomial (Fin (k + 1)) F :=
          ∏ r : Fin (k + 1), PaperLib.Matrix.polyEvalMatrix (fTuple u S) (σ r) r
        have hsign : (Equiv.Perm.sign σ • Pσ).totalDegree ≤ Pσ.totalDegree := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
          · rw [hs, one_smul]
          · rw [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
            have hneg : -Pσ = MvPolynomial.C (-1 : F) * Pσ := by simp
            rw [hneg]
            exact (MvPolynomial.totalDegree_mul _ _).trans
              (by rw [MvPolynomial.totalDegree_C, zero_add])
        refine hsign.trans ((totalDegree_finset_prod_le Finset.univ _).trans ?_)
        calc ∑ r : Fin (k + 1),
              (PaperLib.Matrix.polyEvalMatrix (fTuple u S) (σ r) r).totalDegree
            ≤ ∑ _r : Fin (k + 1), n := Finset.sum_le_sum fun r _ ↦ hentry_deg S (σ r) r
          _ = (k + 1) * n := by simp
      calc (P_poly u).totalDegree
          ≤ ∑ S ∈ subs.attach, (PaperLib.Matrix.polyEvalMatrix (fTuple u S)).det.totalDegree :=
            totalDegree_finset_prod_le subs.attach _
        _ ≤ ∑ _S ∈ subs.attach, (k + 1) * n := Finset.sum_le_sum fun S _ ↦ hdet_deg S
        _ = subs.attach.card * ((k + 1) * n) := by simp
        _ = D := by rw [Finset.card_attach, hsubs_card]; dsimp [D]; ring
    -- Apply Lemma 2.5 (`polynomial_identity_testing_bound`).
    have hpit := polynomial_identity_testing_bound hP_ne hP_deg A hA_ne
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
    have hpow_pos : (0 : ℝ) < (A.card : ℝ) ^ (k + 1) := pow_pos hA_pos (k + 1)
    have hratio : (D : ℝ) / (A.card : ℝ) = 1 / 3 := by
      rw [hA_card]
      push_cast
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hD_ne]
    rw [hratio] at hpit
    have hbad_eq :
        Grid.filter (fun α ↦ (T α).eval u = true) =
          Grid.filter (fun α ↦ MvPolynomial.eval α (P_poly u) = 0) := by
      ext α; simp [hT_iff]
    have hgood_eq :
        Grid.filter (fun α ↦ ((T α).eval u = true ↔ u ∈ sparseDiffSet F n k)) =
          Grid \ Grid.filter (fun α ↦ (T α).eval u = true) := by
      ext α
      by_cases h : (T α).eval u = true <;> simp [hu, h]
    rw [hgood_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ Grid), hbad_eq]
    have hbad_le_grid :
        (Grid.filter (fun α ↦ MvPolynomial.eval α (P_poly u) = 0)).card ≤ Grid.card :=
      Finset.card_filter_le _ _
    rw [Nat.cast_sub hbad_le_grid, hGrid_card, Nat.cast_pow]
    rw [div_le_iff₀ hpow_pos] at hpit
    linarith

/-- **Theorem 3.9 over $\mathbb{R}$ (`thm:probabilistic-sparse-difference`,
`main.tex:888-993`)**: for $1 \le n$ and $1 \le k \le n$,
$\mathrm{PCC}_{\mathbb{R}}(V(\mathsf{SD}_{n,k})) \le 2k + 2$. -/
theorem pccReal_sparseDiffSet_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    pccReal (sparseDiffSet ℝ n k) ≤ 2 * k + 2 :=
  (pccReal_le_pccField (sparseDiffSet ℝ n k)).trans (pccField_sparseDiffSet_le hn hk hkn)

/-- **Theorem 3.9 over $\mathbb{C}$ (`thm:probabilistic-sparse-difference`,
`main.tex:888-993`)**: for $1 \le n$ and $1 \le k \le n$,
$\mathrm{PCC}_{\mathbb{C}}(V(\mathsf{SD}_{n,k})) \le 2k + 2$. -/
theorem pccComplex_sparseDiffSet_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    pccComplex (sparseDiffSet ℂ n k) ≤ 2 * k + 2 :=
  pccField_sparseDiffSet_le hn hk hkn

/-- **Theorem 1.2 (`thm:intro-upper-bound`, `main.tex:200-203`)**: constant probabilistic
communication complexity $\le 2$ for $V(\mathsf{UEQ}_n)$ and bounded-parameter complexity
$\le 2k + 2$ for $V(\mathsf{SD}_{n,k})$ over both $\mathbb{R}$ and $\mathbb{C}$. -/
theorem intro_upper_bound_real_and_complex :
    (∀ n : ℕ, pccReal (unorderedEqualitySet ℝ n) ≤ 2 ∧
      pccComplex (unorderedEqualitySet ℂ n) ≤ 2) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n →
      pccReal (sparseDiffSet ℝ n k) ≤ 2 * k + 2 ∧
        pccComplex (sparseDiffSet ℂ n k) ≤ 2 * k + 2) :=
  ⟨fun n ↦ ⟨pccReal_unorderedEqualitySet_le_two n, pccComplex_unorderedEqualitySet_le_two n⟩,
    fun _ _ hn hk hkn ↦ ⟨pccReal_sparseDiffSet_le hn hk hkn, pccComplex_sparseDiffSet_le hn hk hkn⟩⟩

/-! ### Observation 3.10: Equivalence of Bilinear Forms with Inner Product (`main.tex:1021-1096`) -/

/-- Bilateral linear polynomial reduction between `bfPoly A` on `Fin n` and `ipPoly F A.rank` on
`Fin A.rank` via `Matrix.exists_rank_normal_form`. -/
private theorem exists_linear_reductions_bfPoly_ipPoly {F : Type*} [Field F] {n : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) F) :
    ∃ (φX φY : Fin A.rank → MvPolynomial (Fin n) F)
      (ψX ψY : Fin n → MvPolynomial (Fin A.rank) F),
      (∀ u : (Fin n → F) × (Fin n → F),
        evalXY (bfPoly A) u = evalXY (ipPoly F A.rank) (evalPolyPair φX φY u)) ∧
      (∀ v : (Fin A.rank → F) × (Fin A.rank → F),
        evalXY (ipPoly F A.rank) v = evalXY (bfPoly A) (evalPolyPair ψX ψY v)) := by
  classical
  obtain ⟨V, U, e, hVu, hUu, hnorm⟩ := _root_.Matrix.exists_rank_normal_form A
  obtain ⟨Vu, rfl⟩ := hVu
  obtain ⟨Uu, rfl⟩ := hUu
  let Vinv : _root_.Matrix (Fin n) (Fin n) F := ↑(Vu⁻¹)
  let Uinv : _root_.Matrix (Fin n) (Fin n) F := ↑(Uu⁻¹)
  let D : _root_.Matrix (Fin n) (Fin n) F :=
    (_root_.Matrix.fromBlocks (1 : _root_.Matrix (Fin A.rank) (Fin A.rank) F) 0 0 0).submatrix e e
  have hA_eq : A = Vinv * D * Uinv := by
    have h1 : (Vu : _root_.Matrix (Fin n) (Fin n) F) * A * Uu = D := hnorm
    calc A = Vinv * ((Vu : _root_.Matrix (Fin n) (Fin n) F) * A * Uu) * Uinv := by
          simp only [Vinv, Uinv]
          rw [← _root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc, Units.inv_mul,
            _root_.Matrix.one_mul, _root_.Matrix.mul_assoc, Units.mul_inv, _root_.Matrix.mul_one]
      _ = Vinv * D * Uinv := by rw [h1]
  have hbf_eval (u : (Fin n → F) × (Fin n → F)) :
      evalXY (bfPoly A) u =
        ∑ k : Fin A.rank,
          (∑ i : Fin n, u.1 i * Vinv i (e.symm (Sum.inl k))) *
            (∑ j : Fin n, Uinv (e.symm (Sum.inl k)) j * u.2 j) := by
    simp only [evalXY_bfPoly, hA_eq, _root_.Matrix.mul_apply]
    -- Expand `(Vinv * D * Uinv) i j = ∑ a, ∑ b, Vinv i a * D a b * Uinv b j` and reindex by `e`.
    have hentry (i j : Fin n) :
        (∑ b : Fin n, (∑ a : Fin n, Vinv i a * D a b) * Uinv b j) =
          ∑ k : Fin A.rank, Vinv i (e.symm (Sum.inl k)) * Uinv (e.symm (Sum.inl k)) j := by
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_equiv e.symm _ (fun b ↦ ∑ a : Fin n, Vinv i a * D a b * Uinv b j)
        (fun _ ↦ rfl)]
      rw [Fintype.sum_sum_type]
      have hright0 :
          (∑ r : Fin (Fintype.card (Fin n) - A.rank),
            ∑ a : Fin n, Vinv i a * D a (e.symm (Sum.inr r)) * Uinv (e.symm (Sum.inr r)) j) =
              0 := by
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        rcases ea : e a with k | s <;> simp [D, ea]
      rw [hright0, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Fintype.sum_equiv e.symm _
        (fun a ↦ Vinv i a * D a (e.symm (Sum.inl k)) * Uinv (e.symm (Sum.inl k)) j) (fun _ ↦ rfl)]
      rw [Fintype.sum_sum_type]
      have h2 :
          (∑ s : Fin (Fintype.card (Fin n) - A.rank),
            Vinv i (e.symm (Sum.inr s)) * D (e.symm (Sum.inr s)) (e.symm (Sum.inl k)) *
              Uinv (e.symm (Sum.inl k)) j) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [D]
      rw [h2, add_zero, Finset.sum_eq_single k]
      · simp [D]
      · intro k' _ hk'; simp [D, hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hentry]
    calc (∑ i : Fin n, ∑ j : Fin n,
            (∑ k : Fin A.rank, Vinv i (e.symm (Sum.inl k)) * Uinv (e.symm (Sum.inl k)) j) *
              u.1 i * u.2 j)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin A.rank,
            (u.1 i * Vinv i (e.symm (Sum.inl k))) * (Uinv (e.symm (Sum.inl k)) j * u.2 j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : Fin n, ∑ k : Fin A.rank, ∑ j : Fin n,
            (u.1 i * Vinv i (e.symm (Sum.inl k))) * (Uinv (e.symm (Sum.inl k)) j * u.2 j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin A.rank, ∑ i : Fin n, ∑ j : Fin n,
            (u.1 i * Vinv i (e.symm (Sum.inl k))) * (Uinv (e.symm (Sum.inl k)) j * u.2 j) :=
          Finset.sum_comm
      _ = ∑ k : Fin A.rank,
            (∑ i : Fin n, u.1 i * Vinv i (e.symm (Sum.inl k))) *
              (∑ j : Fin n, Uinv (e.symm (Sum.inl k)) j * u.2 j) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  let φX : Fin A.rank → MvPolynomial (Fin n) F :=
    fun k ↦ ∑ i : Fin n, MvPolynomial.C (Vinv i (e.symm (Sum.inl k))) * MvPolynomial.X i
  let φY : Fin A.rank → MvPolynomial (Fin n) F :=
    fun k ↦ ∑ j : Fin n, MvPolynomial.C (Uinv (e.symm (Sum.inl k)) j) * MvPolynomial.X j
  let ψX : Fin n → MvPolynomial (Fin A.rank) F :=
    fun i ↦ ∑ k : Fin A.rank,
      MvPolynomial.C ((Vu : _root_.Matrix (Fin n) (Fin n) F) (e.symm (Sum.inl k)) i) *
        MvPolynomial.X k
  let ψY : Fin n → MvPolynomial (Fin A.rank) F :=
    fun j ↦ ∑ k : Fin A.rank,
      MvPolynomial.C ((Uu : _root_.Matrix (Fin n) (Fin n) F) j (e.symm (Sum.inl k))) *
        MvPolynomial.X k
  refine ⟨φX, φY, ψX, ψY, fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [hbf_eval u]
    simp only [evalXY_ipPoly, evalPolyPair_fst, evalPolyPair_snd, φX, φY, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · rw [hbf_eval (evalPolyPair ψX ψY v)]
    simp only [evalXY_ipPoly, evalPolyPair_fst, evalPolyPair_snd, ψX, ψY, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hleft (k : Fin A.rank) :
        (∑ i : Fin n,
          (∑ k' : Fin A.rank,
            (Vu : _root_.Matrix (Fin n) (Fin n) F) (e.symm (Sum.inl k')) i * v.1 k') *
            Vinv i (e.symm (Sum.inl k))) = v.1 k := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hVV : (Vu : _root_.Matrix (Fin n) (Fin n) F) * Vinv = 1 := Units.mul_inv Vu
      have hterm (k' : Fin A.rank) :
          (∑ i : Fin n,
            (Vu : _root_.Matrix (Fin n) (Fin n) F) (e.symm (Sum.inl k')) i * v.1 k' *
              Vinv i (e.symm (Sum.inl k))) =
          v.1 k' * ((Vu : _root_.Matrix (Fin n) (Fin n) F) * Vinv)
            (e.symm (Sum.inl k')) (e.symm (Sum.inl k)) := by
        rw [_root_.Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      simp_rw [hterm, hVV, _root_.Matrix.one_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        have hne : e.symm (Sum.inl k') ≠ e.symm (Sum.inl k) :=
          fun h ↦ hk' (Sum.inl_injective (e.symm.injective h))
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hright (k : Fin A.rank) :
        (∑ j : Fin n,
          Uinv (e.symm (Sum.inl k)) j *
            (∑ k' : Fin A.rank,
              (Uu : _root_.Matrix (Fin n) (Fin n) F) j (e.symm (Sum.inl k')) * v.2 k')) =
        v.2 k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hUU : Uinv * (Uu : _root_.Matrix (Fin n) (Fin n) F) = 1 := Units.inv_mul Uu
      have hterm (k' : Fin A.rank) :
          (∑ j : Fin n,
            Uinv (e.symm (Sum.inl k)) j *
              ((Uu : _root_.Matrix (Fin n) (Fin n) F) j (e.symm (Sum.inl k')) * v.2 k')) =
          (Uinv * (Uu : _root_.Matrix (Fin n) (Fin n) F))
            (e.symm (Sum.inl k)) (e.symm (Sum.inl k')) * v.2 k' := by
        rw [_root_.Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hterm, hUU, _root_.Matrix.one_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        have hne : e.symm (Sum.inl k) ≠ e.symm (Sum.inl k') :=
          fun h ↦ hk' (Sum.inl_injective (e.symm.injective h)).symm
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hleft k, hright k]

/-- **Observation 3.10 over $\mathbb{R}$ (`obs:bilinear-inner-product-equivalence`,
`main.tex:1021-1041`)**: for any $A \in \mathbb{R}^{n \times n}$ of rank $r$,
$\mathrm{DCC}_{\mathbb{R}}(S(\mathsf{BF}_{n,A})) = \mathrm{DCC}_{\mathbb{R}}(S(\mathsf{IP}_r))$ and
$\mathrm{PCC}_{\mathbb{R}}(S(\mathsf{BF}_{n,A})) = \mathrm{PCC}_{\mathbb{R}}(S(\mathsf{IP}_r))$. -/
theorem bilinear_form_equiv_ip_real {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℝ) :
    dccReal (thresholdSetXY (bfPoly A)) = dccReal (thresholdSetXY (ipPoly ℝ A.rank)) ∧
      pccReal (thresholdSetXY (bfPoly A)) = pccReal (thresholdSetXY (ipPoly ℝ A.rank)) := by
  obtain ⟨φX, φY, ψX, ψY, hφ, hψ⟩ := exists_linear_reductions_bfPoly_ipPoly A
  have hpre1 : thresholdSetXY (bfPoly A) =
      evalPolyPair φX φY ⁻¹' thresholdSetXY (ipPoly ℝ A.rank) := by
    ext u; simp [hφ u]
  have hpre2 : thresholdSetXY (ipPoly ℝ A.rank) =
      evalPolyPair ψX ψY ⁻¹' thresholdSetXY (bfPoly A) := by
    ext v; simp [hψ v]
  exact ⟨le_antisymm (hpre1 ▸ dccReal_preimage_le φX φY _) (hpre2 ▸ dccReal_preimage_le ψX ψY _),
    le_antisymm (hpre1 ▸ pccReal_preimage_le φX φY _) (hpre2 ▸ pccReal_preimage_le ψX ψY _)⟩

/-- **Observation 3.10 over any field $F$ / $\mathbb{C}$ (`obs:bilinear-inner-product-equivalence`,
`main.tex:1032-1041`)**: for any $A \in F^{n \times n}$ of rank $r$,
$\mathrm{DCC}_F(V(\mathsf{BF}_{n,A})) = \mathrm{DCC}_F(V(\mathsf{IP}_r))$ and
$\mathrm{PCC}_F(V(\mathsf{BF}_{n,A})) = \mathrm{PCC}_F(V(\mathsf{IP}_r))$. -/
theorem bilinear_form_equiv_ip_field {F : Type*} [Field F] {n : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) F) :
    dccField (zeroSetXY (bfPoly A)) = dccField (zeroSetXY (ipPoly F A.rank)) ∧
      pccField (zeroSetXY (bfPoly A)) = pccField (zeroSetXY (ipPoly F A.rank)) := by
  obtain ⟨φX, φY, ψX, ψY, hφ, hψ⟩ := exists_linear_reductions_bfPoly_ipPoly A
  have hpre1 : zeroSetXY (bfPoly A) =
      evalPolyPair φX φY ⁻¹' zeroSetXY (ipPoly F A.rank) := by
    ext u; simp [hφ u]
  have hpre2 : zeroSetXY (ipPoly F A.rank) =
      evalPolyPair ψX ψY ⁻¹' zeroSetXY (bfPoly A) := by
    ext v; simp [hψ v]
  exact ⟨le_antisymm (hpre1 ▸ dccField_preimage_le φX φY _) (hpre2 ▸ dccField_preimage_le ψX ψY _),
    le_antisymm (hpre1 ▸ pccField_preimage_le φX φY _) (hpre2 ▸ pccField_preimage_le ψX ψY _)⟩

/-- Specialization of Observation 3.10 to $\mathbb{C}$ (`main.tex:1032-1041`). -/
theorem bilinear_form_equiv_ip_complex {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℂ) :
    dccComplex (zeroSetXY (bfPoly A)) = dccComplex (zeroSetXY (ipPoly ℂ A.rank)) ∧
      pccComplex (zeroSetXY (bfPoly A)) = pccComplex (zeroSetXY (ipPoly ℂ A.rank)) :=
  bilinear_form_equiv_ip_field A

end Papers.arxiv_2609_17082
