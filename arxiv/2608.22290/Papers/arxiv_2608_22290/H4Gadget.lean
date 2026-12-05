module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Guo, Mark Jerrum, "Approximate
   counting of vertices of 0/1 polytopes: a stronger hardness result", arXiv:2608.22290,
   https://arxiv.org/abs/2608.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22290.ConflictGraph
public import Papers.arxiv_2608_22290.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $H_4$ Super-Vertex and Bridge Gadget Construction and Exact Partition Function

Constructs the polynomial-time gadget graph `buildGadgetGraph N r k edges dummies` (and its
specialization `h4GadgetGraph ψ p` for positive 1-in-3-SAT-3 formulas $\psi$) and proves the exact
state-sum formula for its `#Hom(H_4)` count (`homCount_buildGadgetGraph`):

* Each base vertex $u \in \mathrm{Fin}\, N$ is expanded into a complete bipartite block
  $K_{r, 2r}$ with sides $(X_u, Y_u)$, partitioned into three macro-states:
  - State `0` (`MIXED`: $X_u \subseteq \{10, 01, 11\}$ with at least one vertex in $\{10, 01\}$),
    contributing $(3^r - 1) \cdot 9^r$ colorings of $(X_u, Y_u)$;
  - State `1` (`ALL-11`: $X_u$ identically $11$), contributing $16^r$ colorings of $(X_u, Y_u)$;
  - State `2` (`HAS-00`: $X_u$ contains at least one $00$), contributing $4^r - 3^r$ colorings.
* Each base edge $(u, v)$ is implemented by $k$ parallel 2-vertex bridges $(w_1, w_2)$ with
  $X_u \text{---} w_1 \text{---} w_2 \text{---} X_v$, yielding the exact $3 \times 3$ matrix
  `bridgeWeight` whose $\{0, 1\}$-block is $\begin{pmatrix} 9 & 10 \\ 10 & 11 \end{pmatrix}$.
* Each dummy incidence at $u$ is implemented by $k$ parallel pendant 2-paths
  $X_u \text{---} d_1 \text{---} d_2$, yielding weights `10`, `11`, `4` on states `0`, `1`, `2`.
* Establishes elementary integer bounds for `chooseR L k` and polynomial-time computability of
  `h4GadgetGraph`.
-/

public section

namespace Papers.arxiv_2608_22290

open Cslib.Complexity Cslib.Logic.PL PaperLib Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Gadget Parameters and Pure Integer Bounds -/

/-- Tolerance exponent `L = 3 * m + p + 10`. -/
@[expose] def gadgetL (m p : ℕ) : ℕ :=
  3 * m + p + 10

theorem gadgetL_eq (m p : ℕ) : gadgetL m p = 3 * m + p + 10 := rfl

/-- Bridge multiplicity `k = 70 * (2 * m * (L + 2) + 3 * m + p + 10)`. -/
@[expose] def gadgetK (m p : ℕ) : ℕ :=
  70 * (2 * m * (gadgetL m p + 2) + 3 * m + p + 10)

theorem gadgetK_eq (m p : ℕ) :
    gadgetK m p = 70 * (2 * m * (gadgetL m p + 2) + 3 * m + p + 10) := rfl

/-- Upper search cap for `chooseR L k`. -/
@[expose] def chooseRCap (L k : ℕ) : ℕ :=
  4 * k + 2 * L + 3

/-- Threshold predicate `((3^r - 1) * 9^r * 10^(20*k)) < 2^L * 16^r * 11^(20*k)`. -/
@[expose] def chooseRBelow (L k r : ℕ) : Bool :=
  decide ((3 ^ r - 1) * 9 ^ r * 10 ^ (conflictMaxDeg * k) <
    2 ^ L * 16 ^ r * 11 ^ (conflictMaxDeg * k))

/-- Smallest `r` making `((3^r - 1) * 9^r / 16^r) * (10 / 11)^(20 * k) ≥ 2^L`. -/
@[expose] def chooseR (L k : ℕ) : ℕ :=
  (List.range (chooseRCap L k)).countP (chooseRBelow L k)

/-- Block parameter `r` for a formula of `m` clauses and tolerance `p`. -/
@[expose] def gadgetR (m p : ℕ) : ℕ :=
  chooseR (gadgetL m p) (gadgetK m p)

private lemma chooseR_mono_step (L k r : ℕ)
    (h : chooseRBelow L k r = false) : chooseRBelow L k (r + 1) = false := by
  simp only [chooseRBelow, decide_eq_false_iff_not, not_lt] at h ⊢
  have hpow : (3 ^ r - 1) * 9 ^ r * 16 ≤ (3 ^ (r + 1) - 1) * 9 ^ (r + 1) := by
    have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    have h2 : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow (r + 1) 3 (by decide)
    have hr3 : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ']
    have hr9 : 9 ^ (r + 1) = 9 * 9 ^ r := by rw [pow_succ']
    rw [hr3, hr9]
    have hsub : (3 ^ r - 1) * 16 ≤ (3 * 3 ^ r - 1) * 9 := by omega
    calc (3 ^ r - 1) * 9 ^ r * 16
        = ((3 ^ r - 1) * 16) * 9 ^ r := by ring
      _ ≤ ((3 * 3 ^ r - 1) * 9) * 9 ^ r := Nat.mul_le_mul_right _ hsub
      _ = (3 * 3 ^ r - 1) * (9 * 9 ^ r) := by ring
  calc 2 ^ L * 16 ^ (r + 1) * 11 ^ (conflictMaxDeg * k)
      = (2 ^ L * 16 ^ r * 11 ^ (conflictMaxDeg * k)) * 16 := by rw [pow_succ]; ring
    _ ≤ ((3 ^ r - 1) * 9 ^ r * 10 ^ (conflictMaxDeg * k)) * 16 := Nat.mul_le_mul_right 16 h
    _ = ((3 ^ r - 1) * 9 ^ r * 16) * 10 ^ (conflictMaxDeg * k) := by ring
    _ ≤ ((3 ^ (r + 1) - 1) * 9 ^ (r + 1)) * 10 ^ (conflictMaxDeg * k) :=
        Nat.mul_le_mul_right _ hpow

private lemma chooseRBelow_zero (L k : ℕ) : chooseRBelow L k 0 = true := by
  simp only [chooseRBelow, pow_zero, Nat.sub_self, zero_mul, decide_eq_true_eq]
  positivity

private lemma chooseRBelow_top (L k : ℕ) :
    chooseRBelow L k (4 * k + 2 * L + 2) = false := by
  unfold chooseRBelow
  rw [decide_eq_false_iff_not, not_lt, conflictMaxDeg_eq]
  set r := 4 * k + 2 * L + 2
  have h1 : 3 * (2 ^ L * 16 ^ r * 11 ^ (20 * k)) ≤ 2 * 27 ^ r * 10 ^ (20 * k) := by
    have hk_pow : (16 ^ 4 * 11 ^ 20) ^ k ≤ (27 ^ 4 * 10 ^ 20) ^ k :=
      Nat.pow_le_pow_left (by norm_num) k
    have hL_pow : (2 * 16 ^ 2) ^ L ≤ (27 ^ 2) ^ L :=
      Nat.pow_le_pow_left (by norm_num) L
    have hbase : 3 * 16 ^ 2 ≤ 2 * 27 ^ 2 := by norm_num
    have h16 : 16 ^ r = 16 ^ 2 * (16 ^ 4) ^ k * (16 ^ 2) ^ L := by
      dsimp only [r]
      rw [pow_add, pow_add, pow_mul, pow_mul]
      ring
    have h27 : 27 ^ r = 27 ^ 2 * (27 ^ 4) ^ k * (27 ^ 2) ^ L := by
      dsimp only [r]
      rw [pow_add, pow_add, pow_mul, pow_mul]
      ring
    have h11 : 11 ^ (20 * k) = (11 ^ 20) ^ k := pow_mul 11 20 k
    have h10 : 10 ^ (20 * k) = (10 ^ 20) ^ k := pow_mul 10 20 k
    rw [h16, h27, h11, h10]
    calc 3 * (2 ^ L * (16 ^ 2 * (16 ^ 4) ^ k * (16 ^ 2) ^ L) * (11 ^ 20) ^ k)
        = (3 * 16 ^ 2) * ((16 ^ 4 * 11 ^ 20) ^ k * (2 * 16 ^ 2) ^ L) := by
            rw [mul_pow, mul_pow]; ring
      _ ≤ (2 * 27 ^ 2) * ((27 ^ 4 * 10 ^ 20) ^ k * (27 ^ 2) ^ L) :=
            Nat.mul_le_mul hbase (Nat.mul_le_mul hk_pow hL_pow)
      _ = 2 * (27 ^ 2 * (27 ^ 4) ^ k * (27 ^ 2) ^ L) * (10 ^ 20) ^ k := by
            rw [mul_pow]; ring
  have h2 : 2 * 27 ^ r ≤ 3 * ((3 ^ r - 1) * 9 ^ r) := by
    have h3pos : 3 ≤ 3 ^ r := by
      have hr1 : 1 ≤ r := by dsimp [r]; omega
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr1
    have h27eq : 27 ^ r = 3 ^ r * 9 ^ r := by
      have h27 : (27 : ℕ) = 3 * 9 := rfl
      rw [h27, mul_pow]
    rw [h27eq]
    have hsub : 2 * 3 ^ r ≤ 3 * (3 ^ r - 1) := by omega
    calc 2 * (3 ^ r * 9 ^ r) = (2 * 3 ^ r) * 9 ^ r := by ring
      _ ≤ (3 * (3 ^ r - 1)) * 9 ^ r := Nat.mul_le_mul_right _ hsub
      _ = 3 * ((3 ^ r - 1) * 9 ^ r) := by ring
  have h3 : 3 * (2 ^ L * 16 ^ r * 11 ^ (20 * k)) ≤
      3 * ((3 ^ r - 1) * 9 ^ r * 10 ^ (20 * k)) := by
    calc 3 * (2 ^ L * 16 ^ r * 11 ^ (20 * k))
        ≤ 2 * 27 ^ r * 10 ^ (20 * k) := h1
      _ ≤ (3 * ((3 ^ r - 1) * 9 ^ r)) * 10 ^ (20 * k) := Nat.mul_le_mul_right _ h2
      _ = 3 * ((3 ^ r - 1) * 9 ^ r * 10 ^ (20 * k)) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by decide)

private lemma countP_range_monotone_threshold (f : ℕ → Bool) (n : ℕ)
    (hmono : ∀ r, f r = false → f (r + 1) = false)
    (h0 : f 0 = true) (htop : f n = false) :
    let r := (List.range (n + 1)).countP f
    1 ≤ r ∧ r ≤ n ∧ f r = false ∧ f (r - 1) = true := by
  have hdown : ∀ a b, a ≤ b → f b = true → f a = true := by
    intro a b hab hb
    by_contra hfa
    have hfa' : f a = false := Bool.eq_false_iff.2 hfa
    have hgrow : ∀ d, f (a + d) = false := by
      intro d
      induction d with
      | zero => simpa using hfa'
      | succ d ih => exact hmono (a + d) ih
    have hfb : f b = false := by
      have := hgrow (b - a)
      rwa [Nat.add_sub_of_le hab] at this
    exact Bool.false_ne_true (hfb.symm.trans hb)
  have hex : ∃ r ≤ n, f r = false ∧ ∀ i < r, f i = true := by
    have hsat : ∃ r, f r = false := ⟨n, htop⟩
    let r := Nat.find hsat
    have hr_false : f r = false := Nat.find_spec hsat
    have hr_le : r ≤ n := Nat.find_min' hsat htop
    have hr_lt : ∀ i < r, f i = true := fun i hi =>
      Bool.eq_true_of_not_eq_false (Nat.find_min hsat hi)
    exact ⟨r, hr_le, hr_false, hr_lt⟩
  obtain ⟨r, hr_le, hr_false, hr_lt⟩ := hex
  have hr_pos : 1 ≤ r := by
    by_contra h0'
    have hr0 : r = 0 := by omega
    subst hr0
    exact Bool.false_ne_true (hr_false.symm.trans h0)
  have hcount : (List.range (n + 1)).countP f = r := by
    have hsplit : List.range (n + 1) =
        List.range r ++ (List.range (n + 1 - r)).map (· + r) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases hir : i < r
        · rw [List.getElem_append_left (by simp [hir])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range, List.getElem_map, List.getElem_range]
          omega
    rw [hsplit, List.countP_append]
    have h1 : (List.range r).countP f = r := by
      rw [List.countP_eq_length.2 (fun i hi => hr_lt i (List.mem_range.1 hi)), List.length_range]
    have h2 : ((List.range (n + 1 - r)).map (· + r)).countP f = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨d, _, rfl⟩ := hx
      have hf : f (d + r) = false := by
        by_contra htr
        have htr' : f (d + r) = true := Bool.eq_true_of_not_eq_false htr
        exact Bool.false_ne_true (hr_false.symm.trans (hdown r (d + r) (by omega) htr'))
      simp [hf]
    rw [h1, h2, add_zero]
  dsimp only
  rw [hcount]
  exact ⟨hr_pos, hr_le, hr_false, hr_lt (r - 1) (by omega)⟩

theorem chooseR_spec (L k : ℕ) :
    1 ≤ chooseR L k ∧
      chooseR L k ≤ 4 * k + 2 * L + 2 ∧
      2 ^ L * 16 ^ (chooseR L k) * 11 ^ (conflictMaxDeg * k) ≤
        (3 ^ (chooseR L k) - 1) * 9 ^ (chooseR L k) * 10 ^ (conflictMaxDeg * k) ∧
      (3 ^ (chooseR L k) - 1) * 9 ^ (chooseR L k) * 10 ^ (conflictMaxDeg * k) ≤
        4 * 2 ^ L * 16 ^ (chooseR L k) * 11 ^ (conflictMaxDeg * k) := by
  have h := countP_range_monotone_threshold (chooseRBelow L k) (4 * k + 2 * L + 2)
    (chooseR_mono_step L k) (chooseRBelow_zero L k) (chooseRBelow_top L k)
  change 1 ≤ chooseR L k ∧ chooseR L k ≤ 4 * k + 2 * L + 2 ∧
      chooseRBelow L k (chooseR L k) = false ∧ chooseRBelow L k (chooseR L k - 1) = true at h
  obtain ⟨hpos, hle, hlow_b, hhi_b⟩ := h
  simp only [chooseRBelow, decide_eq_false_iff_not, not_lt, decide_eq_true_eq] at hlow_b hhi_b
  refine ⟨hpos, hle, hlow_b, ?_⟩
  set r := chooseR L k
  rcases (show r = 1 ∨ 2 ≤ r by omega) with hr1 | hr2
  · rw [hr1]
    have hpow10 : 10 ^ (conflictMaxDeg * k) ≤ 11 ^ (conflictMaxDeg * k) :=
      Nat.pow_le_pow_left (by decide) _
    have h2L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    calc (3 ^ 1 - 1) * 9 ^ 1 * 10 ^ (conflictMaxDeg * k)
        = 18 * 10 ^ (conflictMaxDeg * k) := by norm_num
      _ ≤ 64 * 11 ^ (conflictMaxDeg * k) := Nat.mul_le_mul (by decide) hpow10
      _ = 4 * 1 * 16 ^ 1 * 11 ^ (conflictMaxDeg * k) := by norm_num
      _ ≤ 4 * 2 ^ L * 16 ^ 1 * 11 ^ (conflictMaxDeg * k) := by
          gcongr
  · have hr_eq : r = (r - 1) + 1 := by omega
    have h3_ge : 3 ≤ 3 ^ (r - 1) := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : (3 ^ r - 1) * 9 ^ r ≤ 64 * ((3 ^ (r - 1) - 1) * 9 ^ (r - 1)) := by
      conv_lhs => rw [hr_eq]
      rw [pow_succ', pow_succ']
      have hlin : (3 * 3 ^ (r - 1) - 1) * 9 ≤ 64 * (3 ^ (r - 1) - 1) := by omega
      calc (3 * 3 ^ (r - 1) - 1) * (9 * 9 ^ (r - 1))
          = ((3 * 3 ^ (r - 1) - 1) * 9) * 9 ^ (r - 1) := by ring
        _ ≤ (64 * (3 ^ (r - 1) - 1)) * 9 ^ (r - 1) := Nat.mul_le_mul_right _ hlin
        _ = 64 * ((3 ^ (r - 1) - 1) * 9 ^ (r - 1)) := by ring
    have h16_eq : 16 ^ r = 16 * 16 ^ (r - 1) := by
      conv_lhs => rw [hr_eq]
      rw [pow_succ']
    calc (3 ^ r - 1) * 9 ^ r * 10 ^ (conflictMaxDeg * k)
        ≤ 64 * ((3 ^ (r - 1) - 1) * 9 ^ (r - 1)) * 10 ^ (conflictMaxDeg * k) :=
            Nat.mul_le_mul_right _ hstep
      _ = 64 * ((3 ^ (r - 1) - 1) * 9 ^ (r - 1) * 10 ^ (conflictMaxDeg * k)) := by ring
      _ ≤ 64 * (2 ^ L * 16 ^ (r - 1) * 11 ^ (conflictMaxDeg * k)) :=
            Nat.mul_le_mul_left 64 hhi_b.le
      _ = 4 * 2 ^ L * (16 * 16 ^ (r - 1)) * 11 ^ (conflictMaxDeg * k) := by ring
      _ = 4 * 2 ^ L * 16 ^ r * 11 ^ (conflictMaxDeg * k) := by rw [← h16_eq]

theorem lt_chooseR (L k : ℕ) : L < chooseR L k := by
  have hlow := (chooseR_spec L k).2.2.1
  set r := chooseR L k
  have hlt : 2 ^ L * (16 ^ r * 11 ^ (conflictMaxDeg * k)) <
      2 ^ r * (16 ^ r * 11 ^ (conflictMaxDeg * k)) := by
    have hsub_lt : (3 ^ r - 1) * 9 ^ r < 27 ^ r := by
      have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
      have h9 : 0 < 9 ^ r := by positivity
      have h27 : 27 ^ r = 3 ^ r * 9 ^ r := by
        have h27' : (27 : ℕ) = 3 * 9 := rfl
        rw [h27', mul_pow]
      rw [h27]
      exact Nat.mul_lt_mul_of_pos_right (by omega) h9
    have h27_le : 27 ^ r ≤ (2 * 16) ^ r := Nat.pow_le_pow_left (by decide) r
    have h10_le : 10 ^ (conflictMaxDeg * k) ≤ 11 ^ (conflictMaxDeg * k) :=
      Nat.pow_le_pow_left (by decide) _
    have h10_pos : 0 < 10 ^ (conflictMaxDeg * k) := by positivity
    calc 2 ^ L * (16 ^ r * 11 ^ (conflictMaxDeg * k))
        = 2 ^ L * 16 ^ r * 11 ^ (conflictMaxDeg * k) := by ring
      _ ≤ (3 ^ r - 1) * 9 ^ r * 10 ^ (conflictMaxDeg * k) := hlow
      _ < 27 ^ r * 10 ^ (conflictMaxDeg * k) := Nat.mul_lt_mul_of_pos_right hsub_lt h10_pos
      _ ≤ (2 * 16) ^ r * 11 ^ (conflictMaxDeg * k) := Nat.mul_le_mul h27_le h10_le
      _ = 2 ^ r * (16 ^ r * 11 ^ (conflictMaxDeg * k)) := by rw [mul_pow]; ring
  have hpos : 0 < 16 ^ r * 11 ^ (conflictMaxDeg * k) := by positivity
  have h2lt : 2 ^ L < 2 ^ r := Nat.lt_of_mul_lt_mul_right hlt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2lt

/-! ### 2. Concrete Gadget Graph Builder `buildGadgetGraph` -/

/-- Offset of the $Y$-blocks in `buildGadgetGraph`. -/
@[expose] def offY (N r : ℕ) : ℕ := N * r

/-- Offset of the real bridge vertices in `buildGadgetGraph`. -/
@[expose] def offE (N r : ℕ) : ℕ := 3 * N * r

/-- Offset of the dummy 2-path vertices in `buildGadgetGraph`. -/
@[expose] def offD (N r k M : ℕ) : ℕ := 3 * N * r + 2 * M * k

/-- Total vertex count of `buildGadgetGraph N r k edges dummies`. -/
@[expose] def gadgetTotalV (N r k M Dtot : ℕ) : ℕ :=
  3 * N * r + 2 * M * k + 2 * Dtot * k

/-- Complete bipartite edges between $X_u$ (`r` vertices) and $Y_u$ (`2 * r` vertices) for all
`u < N`. -/
@[expose] def xyGadgetEdges (N r : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun u =>
    (List.range r).flatMap fun t₁ =>
      (List.range (2 * r)).map fun t₂ =>
        (u * r + t₁, offY N r + u * (2 * r) + t₂)

/-- Real bridge edges: for each edge index `ei < edges.length` with endpoints `(u, v)` and each
`j < k`, connect $X_u \text{---} w_1 \text{---} w_2 \text{---} X_v$. -/
@[expose] def realBridgeEdges (N r k : ℕ) (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range edges.length).flatMap fun ei =>
    let e := edges.getD ei (0, 0)
    (List.range k).flatMap fun j =>
      let w1 := offE N r + 2 * (ei * k + j)
      let w2 := w1 + 1
      (w1, w2) ::
        (((List.range r).map fun t => (e.1 * r + t, w1)) ++
         ((List.range r).map fun t => (e.2 * r + t, w2)))

/-- Dummy 2-path edges: for each dummy entry `di < dummies.length` at vertex `u` and each `j < k`,
connect $X_u \text{---} d_1 \text{---} d_2$. -/
@[expose] def dummyBridgeEdges (N r k M : ℕ) (dummies : List ℕ) : List (ℕ × ℕ) :=
  (List.range dummies.length).flatMap fun di =>
    let u := dummies.getD di 0
    (List.range k).flatMap fun j =>
      let d1 := offD N r k M + 2 * (di * k + j)
      let d2 := d1 + 1
      (d1, d2) :: ((List.range r).map fun t => (u * r + t, d1))

/-- Concrete `Cslib.Complexity.Graph` implementing the super-vertex and bridge gadget. -/
@[expose] def buildGadgetGraph (N r k : ℕ) (edges : List (ℕ × ℕ)) (dummies : List ℕ) : Graph where
  vertices := List.range (gadgetTotalV N r k edges.length dummies.length)
  edges := xyGadgetEdges N r ++ realBridgeEdges N r k edges ++
    dummyBridgeEdges N r k edges.length dummies

/-- The `#Hom(H_4)` gadget graph for a positive 1-in-3-SAT-3 formula `ψ` and tolerance `p`. -/
@[expose] def h4GadgetGraph (ψ : CNF ℕ) (p : ℕ) : Graph :=
  buildGadgetGraph (3 * ψ.length) (gadgetR ψ.length p) (gadgetK ψ.length p)
    (conflictEdges ψ) (conflictDummyList ψ)

/-! ### 3. Local Block States and Exact Fiber Cardinalities -/

/-- Unlooped leaf vertex `00` of $H_4$ (gadget-internal alias). -/
@[expose] def h4Zero : H4Vertex := ![false, false]

/-- Looped hub vertex `11` of $H_4$ (gadget-internal alias). -/
@[expose] def h4Hub : H4Vertex := ![true, true]

/-- Macro-state of an $X$-block `x : Fin r → H4Vertex`:
`0` (`MIXED`, no `00` and not all `11`), `1` (`ALL-11`), or `2` (`HAS-00`). -/
@[expose] def blockState {r : ℕ} (x : Fin r → H4Vertex) : Fin 3 :=
  if ∃ t : Fin r, x t = h4Zero then 2
  else if ∀ t : Fin r, x t = h4Hub then 1
  else 0

/-- Admissibility of a single neighbor color `w : H4Vertex` adjacent to every vertex of an $X$-block
in macro-state `s : Fin 3`. -/
@[expose] def allowedNeighbor (s : Fin 3) (w : H4Vertex) : Prop :=
  match s.1 with
  | 0 => w ≠ h4Zero
  | 1 => True
  | _ => w = h4Hub

instance instDecidableAllowedNeighbor (s : Fin 3) (w : H4Vertex) :
    Decidable (allowedNeighbor s w) :=
  match s with
  | ⟨0, _⟩ => inferInstanceAs (Decidable (w ≠ h4Zero))
  | ⟨1, _⟩ => inferInstanceAs (Decidable True)
  | ⟨_ + 2, _⟩ => inferInstanceAs (Decidable (w = h4Hub))

/-- Weight of an $(X_u, Y_u)$ block in macro-state `s : Fin 3`. -/
@[expose] def stateXYWeight (r : ℕ) (s : Fin 3) : ℕ :=
  match s.1 with
  | 0 => (3 ^ r - 1) * 9 ^ r
  | 1 => 16 ^ r
  | _ => 4 ^ r - 3 ^ r

theorem stateXYWeight_zero (r : ℕ) : stateXYWeight r 0 = (3 ^ r - 1) * 9 ^ r := rfl
theorem stateXYWeight_one (r : ℕ) : stateXYWeight r 1 = 16 ^ r := rfl
theorem stateXYWeight_two (r : ℕ) : stateXYWeight r 2 = 4 ^ r - 3 ^ r := rfl

/-- Exact number of valid bridge colorings `(w₁, w₂)` given macro-states `(s₁, s₂)`. -/
@[expose] def bridgeWeight (s₁ s₂ : Fin 3) : ℕ :=
  match s₁.1, s₂.1 with
  | 0, 0 => 9
  | 0, 1 => 10
  | 0, _ => 3
  | 1, 0 => 10
  | 1, 1 => 11
  | 1, _ => 4
  | _, 0 => 3
  | _, 1 => 4
  | _, _ => 1

theorem bridgeWeight_zero_zero : bridgeWeight 0 0 = 9 := rfl
theorem bridgeWeight_zero_one : bridgeWeight 0 1 = 10 := rfl
theorem bridgeWeight_one_zero : bridgeWeight 1 0 = 10 := rfl
theorem bridgeWeight_one_one : bridgeWeight 1 1 = 11 := rfl

/-- Exact number of valid dummy 2-path colorings `(d₁, d₂)` given macro-state `s`. -/
@[expose] def dummyWeight (s : Fin 3) : ℕ :=
  match s.1 with
  | 0 => 10
  | 1 => 11
  | _ => 4

theorem dummyWeight_zero : dummyWeight 0 = 10 := rfl
theorem dummyWeight_one : dummyWeight 1 = 11 := rfl

private lemma h4Adj_all_iff_allowedNeighbor {r : ℕ} (x : Fin r → H4Vertex) (w : H4Vertex) :
    (∀ t : Fin r, h4Graph.Adj (x t) w) ↔ allowedNeighbor (blockState x) w := by
  have h00_adj : ∀ c : H4Vertex, h4Graph.Adj h4Zero c ↔ c = h4Hub := by decide
  have h11_adj : ∀ c : H4Vertex, h4Graph.Adj h4Hub c := by decide
  have hmid_adj : ∀ c d : H4Vertex, c ≠ h4Zero → c ≠ h4Hub → (h4Graph.Adj c d ↔ d ≠ h4Zero) := by
    decide
  unfold blockState
  split_ifs with hhas00 hall11
  · simp only [allowedNeighbor]
    refine ⟨fun h => ?_, fun hw t => ?_⟩
    · obtain ⟨t, ht⟩ := hhas00
      exact (h00_adj w).1 (ht ▸ h t)
    · subst hw
      exact h4Graph.symm (h11_adj (x t))
  · simp only [allowedNeighbor, Fin.val_one, iff_true]
    intro t
    rw [hall11 t]
    exact h11_adj w
  · simp only [allowedNeighbor, Fin.val_zero]
    push Not at hhas00 hall11
    obtain ⟨t₀, ht₀⟩ := hall11
    refine ⟨fun h => (hmid_adj (x t₀) w (hhas00 t₀) ht₀).1 (h t₀), fun hw t => ?_⟩
    by_cases h11 : x t = h4Hub
    · rw [h11]; exact h11_adj w
    · exact (hmid_adj (x t) w (hhas00 t) h11).2 hw

private lemma card_bridge_fiber (s₁ s₂ : Fin 3) :
    (Finset.univ.filter fun p : H4Vertex × H4Vertex =>
      h4Graph.Adj p.1 p.2 ∧ allowedNeighbor s₁ p.1 ∧ allowedNeighbor s₂ p.2).card =
      bridgeWeight s₁ s₂ := by
  rcases s₁ with ⟨_ | _ | _, _⟩ <;> rcases s₂ with ⟨_ | _ | _, _⟩ <;>
    simp only [allowedNeighbor, bridgeWeight] <;> decide

private lemma card_dummy_fiber (s : Fin 3) :
    (Finset.univ.filter fun p : H4Vertex × H4Vertex =>
      h4Graph.Adj p.1 p.2 ∧ allowedNeighbor s p.1).card = dummyWeight s := by
  rcases s with ⟨_ | _ | _, _⟩ <;> simp only [allowedNeighbor, dummyWeight] <;> decide

private def yChoices (r : ℕ) (s : Fin 3) : ℕ :=
  match s.1 with
  | 0 => 9 ^ r
  | 1 => 16 ^ r
  | _ => 1

private def xStateCount (r : ℕ) (s : Fin 3) : ℕ :=
  match s.1 with
  | 0 => 3 ^ r - 1
  | 1 => 1
  | _ => 4 ^ r - 3 ^ r

private lemma xStateCount_mul_yChoices (r : ℕ) (s : Fin 3) :
    xStateCount r s * yChoices r s = stateXYWeight r s := by
  fin_cases s <;> simp [xStateCount, yChoices, stateXYWeight]

private lemma card_y_fiber {r : ℕ} (x : Fin r → H4Vertex) :
    (Finset.univ.filter fun y : Fin (2 * r) → H4Vertex =>
      ∀ t₁ : Fin r, ∀ t₂ : Fin (2 * r), h4Graph.Adj (x t₁) (y t₂)).card =
      yChoices r (blockState x) := by
  have heq :
      (Finset.univ.filter fun y : Fin (2 * r) → H4Vertex =>
        ∀ t₁ : Fin r, ∀ t₂ : Fin (2 * r), h4Graph.Adj (x t₁) (y t₂)) =
      Fintype.piFinset (fun _ : Fin (2 * r) =>
        Finset.univ.filter fun w : H4Vertex => allowedNeighbor (blockState x) w) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h t₂; exact (h4Adj_all_iff_allowedNeighbor x (y t₂)).1 (fun t₁ => h t₁ t₂)
    · intro h t₁ t₂; exact (h4Adj_all_iff_allowedNeighbor x (y t₂)).2 (h t₂) t₁
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingle : ∀ s : Fin 3,
      (Finset.univ.filter fun w : H4Vertex => allowedNeighbor s w).card =
        match s.1 with | 0 => 3 | 1 => 4 | _ => 1 := by
    intro s; rcases s with ⟨_ | _ | _, _⟩ <;> simp only [allowedNeighbor] <;> decide
  rw [hsingle (blockState x)]
  cases h : (blockState x).1 with
  | zero =>
    simp only [yChoices, h, pow_mul]
    norm_num
  | succ n =>
    cases n with
    | zero =>
      simp only [yChoices, h, pow_mul]
      norm_num
    | succ _ =>
      simp [yChoices, h]

private lemma card_xState_fiber {r : ℕ} (s : Fin 3) :
    (Finset.univ.filter fun x : Fin r → H4Vertex => blockState x = s).card =
      xStateCount r s := by
  let S_no00 : Finset (Fin r → H4Vertex) :=
    Fintype.piFinset (fun _ : Fin r => Finset.univ.filter fun w : H4Vertex => w ≠ h4Zero)
  have hS_no00_card : S_no00.card = 3 ^ r := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : (Finset.univ.filter fun w : H4Vertex => w ≠ h4Zero).card = 3 := by decide
    rw [h3]
  have hall_card : Fintype.card (Fin r → H4Vertex) = 4 ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h4 : Fintype.card H4Vertex = 4 := by decide
    rw [h4]
  let const11 : Fin r → H4Vertex := fun _ => h4Hub
  have h11_mem : const11 ∈ S_no00 := by
    rw [Fintype.mem_piFinset]
    intro _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, const11]; decide
  fin_cases s <;> dsimp only
  · change (Finset.univ.filter fun x : Fin r → H4Vertex => blockState x = 0).card =
      xStateCount r 0
    have hset : (Finset.univ.filter fun x : Fin r → H4Vertex => blockState x = 0) =
        S_no00.erase const11 := by
      ext x
      rw [Finset.mem_filter, Finset.mem_erase]
      simp only [Finset.mem_univ, true_and, S_no00, Fintype.mem_piFinset, Finset.mem_filter]
      unfold blockState
      constructor
      · intro h
        split_ifs at h with h1 h2
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · push Not at h1 h2
          exact ⟨fun heq => by obtain ⟨t, ht⟩ := h2; exact ht (congrFun heq t), h1⟩
      · rintro ⟨hne, hno0⟩
        have hnot1 : ¬ ∃ t : Fin r, x t = h4Zero := by push Not; exact hno0
        have hnot2 : ¬ ∀ t : Fin r, x t = h4Hub := fun hall => hne (funext hall)
        simp [hnot1, hnot2]
    rw [hset, Finset.card_erase_of_mem h11_mem, hS_no00_card]
    rfl
  · change (Finset.univ.filter fun x : Fin r → H4Vertex => blockState x = 1).card =
      xStateCount r 1
    have hset : (Finset.univ.filter fun x : Fin r → H4Vertex => blockState x = 1) =
        {const11} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      unfold blockState
      constructor
      · intro h
        split_ifs at h with h1 h2
        · exact absurd h (by decide)
        · exact funext h2
        · exact absurd h (by decide)
      · rintro rfl
        have hne : h4Hub ≠ h4Zero := by decide
        have hall2 : ∀ t : Fin r, const11 t = h4Hub := fun _ => rfl
        simp [hall2, hne]
    rw [hset, Finset.card_singleton]
    rfl
  · change (Finset.univ.filter fun x : Fin r → H4Vertex => blockState x = 2).card =
      xStateCount r 2
    have hset : (Finset.univ.filter fun x : Fin r → H4Vertex => blockState x = 2) =
        S_no00ᶜ := by
      ext x
      rw [Finset.mem_filter, Finset.mem_compl]
      simp only [Finset.mem_univ, true_and, S_no00, Fintype.mem_piFinset, Finset.mem_filter]
      unfold blockState
      constructor
      · intro h
        split_ifs at h with h1 h2
        · push Not; exact h1
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · intro hnot
        push Not at hnot
        simp [hnot]
    rw [hset, Finset.card_compl, hall_card, hS_no00_card]
    rfl

/-! ### 4. Exact Partition-Function Formula `homCount_buildGadgetGraph` -/

private abbrev GadgetParts (N r k M Dtot : ℕ) :=
  (Fin N → Fin r → H4Vertex) ×
  (Fin N → Fin (2 * r) → H4Vertex) ×
  (Fin M → Fin k → H4Vertex × H4Vertex) ×
  (Fin Dtot → Fin k → H4Vertex × H4Vertex)

private lemma mul_add_div_mod {a b c : ℕ} (hb : b < c) :
    (a * c + b) / c = a ∧ (a * c + b) % c = b := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ hb)
  exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hb, add_zero],
    by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩

private lemma mul_add_lt_mul {a A b c : ℕ} (ha : a < A) (hb : b < c) :
    a * c + b < A * c := by
  calc a * c + b < a * c + c := Nat.add_lt_add_left hb _
    _ = (a + 1) * c := by ring
    _ ≤ A * c := Nat.mul_le_mul_right c ha

private def splitColoring (N r k M Dtot : ℕ)
    (c : Fin (gadgetTotalV N r k M Dtot) → H4Vertex) :
    GadgetParts N r k M Dtot :=
  (fun u t => c ⟨u.1 * r + t.1, by
      have h3 : 3 * N * r = 3 * (N * r) := by ring
      have := mul_add_lt_mul u.2 t.2; dsimp [gadgetTotalV]; omega⟩,
   fun u t => c ⟨offY N r + u.1 * (2 * r) + t.1, by
      have h3 : 3 * N * r = N * r + N * (2 * r) := by ring
      have := mul_add_lt_mul u.2 t.2; dsimp [gadgetTotalV, offY]; omega⟩,
   fun ei j =>
     (c ⟨offE N r + 2 * (ei.1 * k + j.1), by
        have h2M : 2 * M * k = 2 * (M * k) := by ring
        have := mul_add_lt_mul ei.2 j.2; dsimp [gadgetTotalV, offE]; omega⟩,
      c ⟨offE N r + 2 * (ei.1 * k + j.1) + 1, by
        have h2M : 2 * M * k = 2 * (M * k) := by ring
        have := mul_add_lt_mul ei.2 j.2; dsimp [gadgetTotalV, offE]; omega⟩),
   fun di j =>
     (c ⟨offD N r k M + 2 * (di.1 * k + j.1), by
        have h2D : 2 * Dtot * k = 2 * (Dtot * k) := by ring
        have := mul_add_lt_mul di.2 j.2; dsimp [gadgetTotalV, offD]; omega⟩,
      c ⟨offD N r k M + 2 * (di.1 * k + j.1) + 1, by
        have h2D : 2 * Dtot * k = 2 * (Dtot * k) := by ring
        have := mul_add_lt_mul di.2 j.2; dsimp [gadgetTotalV, offD]; omega⟩))

private def mergeColoring (N r k M Dtot : ℕ) (p : GadgetParts N r k M Dtot)
    (v : Fin (gadgetTotalV N r k M Dtot)) : H4Vertex :=
  if h1 : v.1 < N * r then
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp at h1
      · exact hpos
    p.1 ⟨v.1 / r, (Nat.div_lt_iff_lt_mul hr).2 h1⟩ ⟨v.1 % r, Nat.mod_lt _ hr⟩
  else if h2 : v.1 < 3 * N * r then
    have hr : 0 < 2 * r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp at h2
      · omega
    let idx := v.1 - N * r
    p.2.1 ⟨idx / (2 * r), (Nat.div_lt_iff_lt_mul hr).2 (by
      have h3 : 3 * N * r = N * r + N * (2 * r) := by ring
      dsimp [idx]; omega)⟩
      ⟨idx % (2 * r), Nat.mod_lt _ hr⟩
  else if h3 : v.1 < 3 * N * r + 2 * M * k then
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at h3; omega
      · exact hpos
    let idx := (v.1 - 3 * N * r) / 2
    let pair := p.2.2.1 ⟨idx / k, (Nat.div_lt_iff_lt_mul hk).2 (by
      have h2M : 2 * M * k = 2 * (M * k) := by ring
      dsimp [idx]; omega)⟩
      ⟨idx % k, Nat.mod_lt _ hk⟩
    if (v.1 - 3 * N * r) % 2 = 0 then pair.1 else pair.2
  else
    have hk : 0 < k := by
      have hv := v.2
      dsimp [gadgetTotalV] at hv
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hv; omega
      · exact hpos
    let idx := (v.1 - (3 * N * r + 2 * M * k)) / 2
    let pair := p.2.2.2
      ⟨idx / k, (Nat.div_lt_iff_lt_mul hk).2 (by
        have hv := v.2
        have h2D : 2 * Dtot * k = 2 * (Dtot * k) := by ring
        dsimp [idx, gadgetTotalV] at *; omega)⟩
      ⟨idx % k, Nat.mod_lt _ hk⟩
    if (v.1 - (3 * N * r + 2 * M * k)) % 2 = 0 then pair.1 else pair.2

private def coloringEquiv (N r k M Dtot : ℕ) :
    (Fin (gadgetTotalV N r k M Dtot) → H4Vertex) ≃ GadgetParts N r k M Dtot where
  toFun := splitColoring N r k M Dtot
  invFun := mergeColoring N r k M Dtot
  left_inv c := by
    funext v
    dsimp only [mergeColoring, splitColoring]
    split_ifs with h1 h2 h3 h3p h4p
    · congr 1; ext; dsimp; exact Nat.div_add_mod' v.1 r
    · congr 1; ext; dsimp [offY]; have := Nat.div_add_mod' (v.1 - N * r) (2 * r); omega
    · congr 1; ext; dsimp [offE]; have := Nat.div_add_mod' ((v.1 - 3 * N * r) / 2) k; omega
    · congr 1; ext; dsimp [offE]; have := Nat.div_add_mod' ((v.1 - 3 * N * r) / 2) k; omega
    · congr 1; ext; dsimp [offD]
      have := Nat.div_add_mod' ((v.1 - (3 * N * r + 2 * M * k)) / 2) k; omega
    · congr 1; ext; dsimp [offD]
      have := Nat.div_add_mod' ((v.1 - (3 * N * r + 2 * M * k)) / 2) k; omega
  right_inv p := by
    have h3eq : 3 * N * r = N * r + N * (2 * r) := by ring
    have h3mul : 3 * N * r = 3 * (N * r) := by ring
    have h2M : 2 * M * k = 2 * (M * k) := by ring
    rcases p with ⟨x, y, w, d⟩
    refine Prod.ext (funext fun u => funext fun t => ?_)
      (Prod.ext (funext fun u => funext fun t => ?_)
        (Prod.ext (funext fun u => funext fun t => Prod.ext ?_ ?_)
          (funext fun u => funext fun t => Prod.ext ?_ ?_)))
    · have hlt := mul_add_lt_mul u.2 t.2
      obtain ⟨hd, hm⟩ := mul_add_div_mod (a := u.1) t.2
      simp only [splitColoring, mergeColoring, hlt, ↓reduceDIte]
      congr 1 <;> (ext; simp [hd, hm])
    · have hlt' := mul_add_lt_mul u.2 t.2
      obtain ⟨hd, hm⟩ := mul_add_div_mod (a := u.1) t.2
      have hge : ¬ (offY N r + u.1 * (2 * r) + t.1 < N * r) := by dsimp [offY]; omega
      have hlt : offY N r + u.1 * (2 * r) + t.1 < 3 * N * r := by dsimp [offY]; omega
      have hsub : offY N r + u.1 * (2 * r) + t.1 - N * r = u.1 * (2 * r) + t.1 := by
        dsimp [offY]; omega
      simp only [splitColoring, mergeColoring, hge, hlt, ↓reduceDIte, hsub]
      congr 1 <;> (ext; simp [hd, hm])
    · have hlt_ek := mul_add_lt_mul u.2 t.2
      obtain ⟨hd, hm⟩ := mul_add_div_mod (a := u.1) t.2
      have h1 : ¬ (offE N r + 2 * (u.1 * k + t.1) < N * r) := by dsimp [offE]; omega
      have h2 : ¬ (offE N r + 2 * (u.1 * k + t.1) < 3 * N * r) := by dsimp [offE]; omega
      have h3 : offE N r + 2 * (u.1 * k + t.1) < 3 * N * r + 2 * M * k := by dsimp [offE]; omega
      have hsub : offE N r + 2 * (u.1 * k + t.1) - 3 * N * r = 2 * (u.1 * k + t.1) := by
        dsimp [offE]; omega
      simp only [splitColoring, mergeColoring, h1, h2, h3, ↓reduceDIte, hsub, Nat.mul_mod_right,
        ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact congrArg Prod.fst (by congr 1 <;> (ext; simp [hd, hm]))
    · have hlt_ek := mul_add_lt_mul u.2 t.2
      obtain ⟨hd, hm⟩ := mul_add_div_mod (a := u.1) t.2
      have h1 : ¬ (offE N r + 2 * (u.1 * k + t.1) + 1 < N * r) := by dsimp [offE]; omega
      have h2 : ¬ (offE N r + 2 * (u.1 * k + t.1) + 1 < 3 * N * r) := by dsimp [offE]; omega
      have h3 : offE N r + 2 * (u.1 * k + t.1) + 1 < 3 * N * r + 2 * M * k := by
        dsimp [offE]; omega
      have hsub : offE N r + 2 * (u.1 * k + t.1) + 1 - 3 * N * r = 2 * (u.1 * k + t.1) + 1 := by
        dsimp [offE]; omega
      have hmod2 : (2 * (u.1 * k + t.1) + 1) % 2 ≠ 0 := by omega
      have hdiv2 : (2 * (u.1 * k + t.1) + 1) / 2 = u.1 * k + t.1 := by omega
      simp only [splitColoring, mergeColoring, h1, h2, h3, ↓reduceDIte, hsub, hmod2, ↓reduceIte,
        hdiv2]
      exact congrArg Prod.snd (by congr 1 <;> (ext; simp [hd, hm]))
    · obtain ⟨hd, hm⟩ := mul_add_div_mod (a := u.1) t.2
      have h1 : ¬ (offD N r k M + 2 * (u.1 * k + t.1) < N * r) := by dsimp [offD]; omega
      have h2 : ¬ (offD N r k M + 2 * (u.1 * k + t.1) < 3 * N * r) := by dsimp [offD]; omega
      have h3 : ¬ (offD N r k M + 2 * (u.1 * k + t.1) < 3 * N * r + 2 * M * k) := by
        dsimp [offD]; omega
      have hsub : offD N r k M + 2 * (u.1 * k + t.1) - (3 * N * r + 2 * M * k) =
          2 * (u.1 * k + t.1) := by dsimp [offD]; omega
      simp only [splitColoring, mergeColoring, h1, h2, h3, ↓reduceDIte, hsub, Nat.mul_mod_right,
        ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact congrArg Prod.fst (by congr 1 <;> (ext; simp [hd, hm]))
    · obtain ⟨hd, hm⟩ := mul_add_div_mod (a := u.1) t.2
      have h1 : ¬ (offD N r k M + 2 * (u.1 * k + t.1) + 1 < N * r) := by dsimp [offD]; omega
      have h2 : ¬ (offD N r k M + 2 * (u.1 * k + t.1) + 1 < 3 * N * r) := by dsimp [offD]; omega
      have h3 : ¬ (offD N r k M + 2 * (u.1 * k + t.1) + 1 < 3 * N * r + 2 * M * k) := by
        dsimp [offD]; omega
      have hsub : offD N r k M + 2 * (u.1 * k + t.1) + 1 - (3 * N * r + 2 * M * k) =
          2 * (u.1 * k + t.1) + 1 := by dsimp [offD]; omega
      have hmod2 : (2 * (u.1 * k + t.1) + 1) % 2 ≠ 0 := by omega
      have hdiv2 : (2 * (u.1 * k + t.1) + 1) / 2 = u.1 * k + t.1 := by omega
      simp only [splitColoring, mergeColoring, h1, h2, h3, ↓reduceDIte, hsub, hmod2, ↓reduceIte,
        hdiv2]
      exact congrArg Prod.snd (by congr 1 <;> (ext; simp [hd, hm]))

/-- **Exact Partition Function of `buildGadgetGraph`**: `#Hom(buildGadgetGraph, H_4)` equals the
sum over all macro-state assignments `cfg : Fin N → Fin 3` of the product of local block, real
bridge, and dummy 2-path weights. -/
theorem homCount_buildGadgetGraph {N r k : ℕ}
    {edges : List (ℕ × ℕ)} {dummies : List ℕ}
    (hedges : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hdummies : ∀ u ∈ dummies, u < N) :
    h4Graph.homCount (buildGadgetGraph N r k edges dummies) =
      ∑ cfg : Fin N → Fin 3,
        (∏ u : Fin N, stateXYWeight r (cfg u)) *
        (∏ ei : Fin edges.length,
          (bridgeWeight
            (cfg ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩)
            (cfg ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩)) ^ k) *
        (∏ di : Fin dummies.length,
          (dummyWeight (cfg ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩)) ^ k) := by
  classical
  let G := buildGadgetGraph N r k edges dummies
  let V := gadgetTotalV N r k edges.length dummies.length
  let _ : Fintype (GadgetParts N r k edges.length dummies.length) :=
    Fintype.ofEquiv (Fin V → H4Vertex) (coloringEquiv N r k edges.length dummies.length)
  -- Step 1: Identify `Hom (ofSimpleGraph G.induced) h4Graph` with colorings `Fin V → H4Vertex`.
  let hV_equiv : {v // v ∈ G.vertices} ≃ Fin V :=
    { toFun := fun v => ⟨v.1, List.mem_range.1 v.2⟩
      invFun := fun i => ⟨i.1, List.mem_range.2 i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hedges_valid : ∀ e ∈ G.edges, e.1 < V ∧ e.2 < V ∧ e.1 ≠ e.2 := by
    have h3eq : 3 * N * r = N * r + N * (2 * r) := by ring
    have h3mul : 3 * N * r = 3 * (N * r) := by ring
    have h2M : 2 * edges.length * k = 2 * (edges.length * k) := by ring
    have h2D : 2 * dummies.length * k = 2 * (dummies.length * k) := by ring
    intro e he
    simp only [G, buildGadgetGraph, List.mem_append] at he
    rcases he with (hxy | hreal) | hdum
    · simp only [xyGadgetEdges, List.mem_flatMap, List.mem_map, List.mem_range] at hxy
      rcases hxy with ⟨u, hu, t₁, ht₁, t₂, ht₂, rfl⟩
      have h1 := mul_add_lt_mul hu ht₁
      have h2 := mul_add_lt_mul hu ht₂
      dsimp only [V, gadgetTotalV, offY]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [realBridgeEdges, List.mem_flatMap, List.mem_range] at hreal
      rcases hreal with ⟨ei, hei, j, hj, hmem⟩
      have he_eq : edges.getD ei (0, 0) = edges[ei] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei]
      have hbu := hedges _ (List.getElem_mem hei)
      have hjk := mul_add_lt_mul hei hj
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
      rcases hmem with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · dsimp only [V, gadgetTotalV, offE]; omega
      · rw [he_eq]
        have hu1 := mul_add_lt_mul hbu.1 ht
        dsimp only [V, gadgetTotalV, offE]; omega
      · rw [he_eq]
        have hu2 := mul_add_lt_mul hbu.2 ht
        dsimp only [V, gadgetTotalV, offE]; omega
    · simp only [dummyBridgeEdges, List.mem_flatMap, List.mem_range] at hdum
      rcases hdum with ⟨di, hdi, j, hj, hmem⟩
      have hd_eq : dummies.getD di 0 = dummies[di] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi]
      have hbu := hdummies _ (List.getElem_mem hdi)
      have hjk := mul_add_lt_mul hdi hj
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hmem
      rcases hmem with rfl | ⟨t, ht, rfl⟩
      · dsimp only [V, gadgetTotalV, offD]; omega
      · rw [hd_eq]
        have hu1 := mul_add_lt_mul hbu ht
        dsimp only [V, gadgetTotalV, offD]; omega
  let IsValidParts (p : GadgetParts N r k edges.length dummies.length) : Prop :=
    (∀ u : Fin N, ∀ t₁ : Fin r, ∀ t₂ : Fin (2 * r), h4Graph.Adj (p.1 u t₁) (p.2.1 u t₂)) ∧
    (∀ ei : Fin edges.length, ∀ j : Fin k,
      h4Graph.Adj (p.2.2.1 ei j).1 (p.2.2.1 ei j).2 ∧
      (∀ t : Fin r, h4Graph.Adj (p.1 ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩ t)
        (p.2.2.1 ei j).1) ∧
      (∀ t : Fin r, h4Graph.Adj (p.1 ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩ t)
        (p.2.2.1 ei j).2)) ∧
    (∀ di : Fin dummies.length, ∀ j : Fin k,
      h4Graph.Adj (p.2.2.2 di j).1 (p.2.2.2 di j).2 ∧
      (∀ t : Fin r, h4Graph.Adj (p.1 ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩ t)
        (p.2.2.2 di j).1))
  have hvalid_iff : ∀ c : Fin V → H4Vertex,
      (∀ a b : Fin V, G.toSimpleGraph.Adj a.1 b.1 → h4Graph.Adj (c a) (c b)) ↔
        IsValidParts (splitColoring N r k edges.length dummies.length c) := by
    intro c
    have hedge_iff : (∀ a b : Fin V, G.toSimpleGraph.Adj a.1 b.1 → h4Graph.Adj (c a) (c b)) ↔
        (∀ e ∈ G.edges, ∀ (h1 : e.1 < V) (h2 : e.2 < V),
          h4Graph.Adj (c ⟨e.1, h1⟩) (c ⟨e.2, h2⟩)) := by
      constructor
      · intro h e he h1 h2
        have hne := (hedges_valid e he).2.2
        exact h ⟨e.1, h1⟩ ⟨e.2, h2⟩ (Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl he⟩)
      · intro h a b hab
        obtain ⟨_, hmem | hmem⟩ := Graph.toSimpleGraph_adj.1 hab
        · exact h (a.1, b.1) hmem a.2 b.2
        · exact h4Graph.symm (h (b.1, a.1) hmem b.2 a.2)
    rw [hedge_iff]
    constructor
    · intro h
      dsimp only [IsValidParts, splitColoring]
      refine ⟨fun u t₁ t₂ => ?_, fun ei j => ⟨?_, fun t => ?_, fun t => ?_⟩,
        fun di j => ⟨?_, fun t => ?_⟩⟩
      · refine h (u.1 * r + t₁.1, offY N r + u.1 * (2 * r) + t₂.1)
          (List.mem_append_left _ (List.mem_append_left _ ?_)) _ _
        simp only [xyGadgetEdges, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨u.1, u.2, t₁.1, t₁.2, t₂.1, t₂.2, rfl⟩
      · refine h (offE N r + 2 * (ei.1 * k + j.1), offE N r + 2 * (ei.1 * k + j.1) + 1)
          (List.mem_append_left _ (List.mem_append_right _ ?_)) _ _
        simp only [realBridgeEdges, List.mem_flatMap, List.mem_range]
        exact ⟨ei.1, ei.2, j.1, j.2, List.mem_cons_self⟩
      · refine h ((edges[ei.1]).1 * r + t.1, offE N r + 2 * (ei.1 * k + j.1))
          (List.mem_append_left _ (List.mem_append_right _ ?_)) _ _
        simp only [realBridgeEdges, List.mem_flatMap, List.mem_range]
        refine ⟨ei.1, ei.2, j.1, j.2, List.mem_cons_of_mem _ (List.mem_append_left _ ?_)⟩
        simp only [List.mem_map, List.mem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem ei.2, Option.getD_some]
        exact ⟨t.1, t.2, rfl⟩
      · refine h ((edges[ei.1]).2 * r + t.1, offE N r + 2 * (ei.1 * k + j.1) + 1)
          (List.mem_append_left _ (List.mem_append_right _ ?_)) _ _
        simp only [realBridgeEdges, List.mem_flatMap, List.mem_range]
        refine ⟨ei.1, ei.2, j.1, j.2, List.mem_cons_of_mem _ (List.mem_append_right _ ?_)⟩
        simp only [List.mem_map, List.mem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem ei.2, Option.getD_some]
        exact ⟨t.1, t.2, rfl⟩
      · refine h (offD N r k edges.length + 2 * (di.1 * k + j.1),
            offD N r k edges.length + 2 * (di.1 * k + j.1) + 1)
          (List.mem_append_right _ ?_) _ _
        simp only [dummyBridgeEdges, List.mem_flatMap, List.mem_range]
        exact ⟨di.1, di.2, j.1, j.2, List.mem_cons_self⟩
      · refine h (dummies[di.1] * r + t.1,
            offD N r k edges.length + 2 * (di.1 * k + j.1))
          (List.mem_append_right _ ?_) _ _
        simp only [dummyBridgeEdges, List.mem_flatMap, List.mem_range]
        refine ⟨di.1, di.2, j.1, j.2, List.mem_cons_of_mem _ ?_⟩
        simp only [List.mem_map, List.mem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem di.2, Option.getD_some]
        exact ⟨t.1, t.2, rfl⟩
    · rintro ⟨hxy, hreal, hdum⟩ e he h1 h2
      simp only [G, buildGadgetGraph, List.mem_append] at he
      rcases he with (he | he) | he
      · simp only [xyGadgetEdges, List.mem_flatMap, List.mem_map, List.mem_range] at he
        rcases he with ⟨u, hu, t₁, ht₁, t₂, ht₂, rfl⟩
        exact hxy ⟨u, hu⟩ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      · simp only [realBridgeEdges, List.mem_flatMap, List.mem_range] at he
        rcases he with ⟨ei, hei, j, hj, hmem⟩
        have he_eq : edges.getD ei (0, 0) = edges[ei] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei]
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
        rcases hmem with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact (hreal ⟨ei, hei⟩ ⟨j, hj⟩).1
        · simp only [he_eq]
          exact (hreal ⟨ei, hei⟩ ⟨j, hj⟩).2.1 ⟨t, ht⟩
        · simp only [he_eq]
          exact (hreal ⟨ei, hei⟩ ⟨j, hj⟩).2.2 ⟨t, ht⟩
      · simp only [dummyBridgeEdges, List.mem_flatMap, List.mem_range] at he
        rcases he with ⟨di, hdi, j, hj, hmem⟩
        have hd_eq : dummies.getD di 0 = dummies[di] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdi]
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hmem
        rcases hmem with rfl | ⟨t, ht, rfl⟩
        · exact (hdum ⟨di, hdi⟩ ⟨j, hj⟩).1
        · simp only [hd_eq]
          exact (hdum ⟨di, hdi⟩ ⟨j, hj⟩).2 ⟨t, ht⟩
  have hhom_eq : h4Graph.homCount G =
      (Finset.univ.filter IsValidParts).card := by
    rw [h4Graph.homCount_eq_card_filter]
    refine Finset.card_bij
      (fun c _ => splitColoring N r k edges.length dummies.length
        (fun i => c (G.vertexEquiv.symm (hV_equiv.symm i))))
      ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine (hvalid_iff _).1 fun a b hab => ?_
      have hadj : G.induced.Adj (G.vertexEquiv (G.vertexEquiv.symm (hV_equiv.symm a)))
          (G.vertexEquiv (G.vertexEquiv.symm (hV_equiv.symm b))) := by
        simpa [hV_equiv] using hab
      exact hc _ _ hadj
    · intro c₁ _ c₂ _ hEq
      have hf : (fun i => c₁ (G.vertexEquiv.symm (hV_equiv.symm i))) =
          (fun i => c₂ (G.vertexEquiv.symm (hV_equiv.symm i))) :=
        (coloringEquiv N r k edges.length dummies.length).injective hEq
      funext i
      have h := congrFun hf (hV_equiv (G.vertexEquiv i))
      simpa [Equiv.symm_apply_apply] using h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let f := (coloringEquiv N r k edges.length dummies.length).symm p
      have hrt : splitColoring N r k edges.length dummies.length f = p :=
        (coloringEquiv N r k edges.length dummies.length).apply_symm_apply p
      refine ⟨fun i => f (hV_equiv (G.vertexEquiv i)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i j hij
        have hvalid := (hvalid_iff f).2 (hrt.symm ▸ hp)
        exact hvalid (hV_equiv (G.vertexEquiv i)) (hV_equiv (G.vertexEquiv j))
          (by simpa [hV_equiv] using hij)
      · have harg :
            (fun i => f (hV_equiv (G.vertexEquiv (G.vertexEquiv.symm (hV_equiv.symm i))))) = f := by
          funext i; simp
        rw [harg]
        exact hrt
  -- Step 2: Sum over `x : Fin N → Fin r → H4Vertex`, factoring `(y, w, d)` cleanly!
  rw [hhom_eq]
  -- Fiber over `p.1 : Fin N → Fin r → H4Vertex`:
  have hfiber_x :
      (Finset.univ.filter IsValidParts).card =
        ∑ x : Fin N → Fin r → H4Vertex,
          (∏ u : Fin N, yChoices r (blockState (x u))) *
          (∏ ei : Fin edges.length,
            (bridgeWeight
              (blockState (x ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩))
              (blockState (x ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩))) ^ k) *
          (∏ di : Fin dummies.length,
            (dummyWeight
              (blockState (x ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩))) ^ k) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    let Yset : Finset (Fin N → Fin (2 * r) → H4Vertex) :=
      Fintype.piFinset fun u => Finset.univ.filter fun yu : Fin (2 * r) → H4Vertex =>
        ∀ t₁ : Fin r, ∀ t₂ : Fin (2 * r), h4Graph.Adj (x u t₁) (yu t₂)
    let Wset : Finset (Fin edges.length → Fin k → H4Vertex × H4Vertex) :=
      Fintype.piFinset fun ei =>
        Fintype.piFinset fun _ : Fin k => Finset.univ.filter fun p : H4Vertex × H4Vertex =>
          h4Graph.Adj p.1 p.2 ∧
            allowedNeighbor (blockState (x ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩))
              p.1 ∧
            allowedNeighbor (blockState (x ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩))
              p.2
    let Dset : Finset (Fin dummies.length → Fin k → H4Vertex × H4Vertex) :=
      Fintype.piFinset fun di =>
        Fintype.piFinset fun _ : Fin k => Finset.univ.filter fun p : H4Vertex × H4Vertex =>
          h4Graph.Adj p.1 p.2 ∧
            allowedNeighbor (blockState (x ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩))
              p.1
    have hbij :
        ((Finset.univ.filter IsValidParts).filter fun p => p.1 = x).card =
          (Yset ×ˢ (Wset ×ˢ Dset)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨⟨hxy, hreal, hdum⟩, rfl⟩ := hp
        rw [Finset.mem_product, Finset.mem_product]
        refine ⟨?_, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro u; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy u⟩
        · rw [Fintype.mem_piFinset]
          intro ei; rw [Fintype.mem_piFinset]
          intro j; refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨hadj, h1, h2⟩ := hreal ei j
          exact ⟨hadj, (h4Adj_all_iff_allowedNeighbor _ _).1 h1,
            (h4Adj_all_iff_allowedNeighbor _ _).1 h2⟩
        · rw [Fintype.mem_piFinset]
          intro di; rw [Fintype.mem_piFinset]
          intro j; refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨hadj, h1⟩ := hdum di j
          exact ⟨hadj, (h4Adj_all_iff_allowedNeighbor _ _).1 h1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.1 hp₁).2
        have h2 := (Finset.mem_filter.1 hp₂).2
        exact Prod.ext (h1.trans h2.symm) heq
      · intro q hq
        rw [Finset.mem_product, Finset.mem_product] at hq
        obtain ⟨hy, hw, hd⟩ := hq
        refine ⟨(x, q), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        refine ⟨?_, ?_, ?_⟩
        · intro u; exact (Finset.mem_filter.1 ((Fintype.mem_piFinset.1 hy) u)).2
        · intro ei j
          have hmem := (Finset.mem_filter.1 ((Fintype.mem_piFinset.1
            ((Fintype.mem_piFinset.1 hw) ei)) j)).2
          exact ⟨hmem.1, (h4Adj_all_iff_allowedNeighbor _ _).2 hmem.2.1,
            (h4Adj_all_iff_allowedNeighbor _ _).2 hmem.2.2⟩
        · intro di j
          have hmem := (Finset.mem_filter.1 ((Fintype.mem_piFinset.1
            ((Fintype.mem_piFinset.1 hd) di)) j)).2
          exact ⟨hmem.1, (h4Adj_all_iff_allowedNeighbor _ _).2 hmem.2⟩
    rw [hbij, Finset.card_product, Finset.card_product, ← mul_assoc]
    have hY_card : Yset.card = ∏ u : Fin N, yChoices r (blockState (x u)) := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun u _ => card_y_fiber (x u)
    have hW_card : Wset.card = ∏ ei : Fin edges.length,
        (bridgeWeight
          (blockState (x ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩))
          (blockState (x ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩))) ^ k := by
      rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun ei _ => ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        card_bridge_fiber]
    have hD_card : Dset.card = ∏ di : Fin dummies.length,
        (dummyWeight
          (blockState (x ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩))) ^ k := by
      rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun di _ => ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        card_dummy_fiber]
    rw [hY_card, hW_card, hD_card]
  -- Step 3: Group `x` by `cfg : Fin N → Fin 3` (`fun u => blockState (x u)`).
  rw [hfiber_x]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun (x : Fin N → Fin r → H4Vertex) (u : Fin N) =>
    blockState (x u)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun cfg _ => ?_
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin N → Fin r → H4Vertex =>
      (fun u => blockState (x u)) = cfg),
      (∏ u : Fin N, yChoices r (blockState (x u))) *
      (∏ ei : Fin edges.length,
        (bridgeWeight
          (blockState (x ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩))
          (blockState (x ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩))) ^ k) *
      (∏ di : Fin dummies.length,
        (dummyWeight
          (blockState (x ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩))) ^ k) =
      (∏ u : Fin N, yChoices r (cfg u)) *
      (∏ ei : Fin edges.length,
        (bridgeWeight
          (cfg ⟨(edges[ei.1]).1, (hedges _ (List.getElem_mem ei.2)).1⟩)
          (cfg ⟨(edges[ei.1]).2, (hedges _ (List.getElem_mem ei.2)).2⟩)) ^ k) *
      (∏ di : Fin dummies.length,
        (dummyWeight (cfg ⟨dummies[di.1], hdummies _ (List.getElem_mem di.2)⟩)) ^ k) := by
    intro x hx
    have hcfg : (fun u => blockState (x u)) = cfg := (Finset.mem_filter.1 hx).2
    have hpt : ∀ u : Fin N, blockState (x u) = cfg u := congrFun hcfg
    simp_rw [hpt]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hfib_card :
      (Finset.univ.filter fun x : Fin N → Fin r → H4Vertex =>
        (fun u => blockState (x u)) = cfg).card = ∏ u : Fin N, xStateCount r (cfg u) := by
    have hset :
        (Finset.univ.filter fun x : Fin N → Fin r → H4Vertex =>
          (fun u => blockState (x u)) = cfg) =
        Fintype.piFinset fun u => Finset.univ.filter fun xu : Fin r → H4Vertex =>
          blockState xu = cfg u := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    rw [hset, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun u _ => card_xState_fiber (cfg u)
  rw [hfib_card, ← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 2
  exact Finset.prod_congr rfl fun u _ => xStateCount_mul_yChoices r (cfg u)

/-! ### 5. Polynomial-Time Computability of `chooseR`, `buildGadgetGraph`, and `h4GadgetGraph` -/

theorem computableInPolyTime_gadgetL :
    ComputableInPolyTime (fun p : ℕ × ℕ => gadgetL p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold gadgetL
  fun_prop

theorem computableInPolyTime_gadgetK :
    ComputableInPolyTime (fun p : ℕ × ℕ => gadgetK p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold gadgetK gadgetL
  fun_prop

theorem computableInPolyTime_chooseR :
    ComputableInPolyTime (fun p : ℕ × ℕ => chooseR p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold chooseR chooseRCap
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.2 + 2 * p.1 + 3)
      (encPair encUnary encUnary) encUnary := by fun_prop
  refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.range.comp hcap) ?_
  unfold chooseRBelow
  let E := encPair (encPair encUnary encUnary) encUnary
  have hL : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) E encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) E encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have h20k : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => conflictMaxDeg * q.1.2) E encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const conflictMaxDeg) hk
  have h3r : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => 3 ^ q.2 - 1) E encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 3) hr)
      (ComputableInPolyTime.const 1)
  have h9r := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 9) hr
  have h10k := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 10) h20k
  have h2L := ComputableInPolyTime.binary_two_pow.comp hL
  have h16r := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 16) hr
  have h11k := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 11) h20k
  exact ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' h3r h9r) h10k)
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' h2L h16r) h11k)

theorem computableInPolyTime_gadgetR :
    ComputableInPolyTime (fun p : ℕ × ℕ => gadgetR p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hcomp := computableInPolyTime_chooseR.comp
    (computableInPolyTime_gadgetL.prod computableInPolyTime_gadgetK)
  have hfn :
      ((fun p : ℕ × ℕ => chooseR p.1 p.2) ∘
        fun p : ℕ × ℕ => (gadgetL p.1 p.2, gadgetK p.1 p.2)) =
      fun p : ℕ × ℕ => gadgetR p.1 p.2 := by
    funext ⟨m, p⟩
    rfl
  rw [← hfn]
  exact hcomp

private lemma computableInPolyTime_xyGadgetEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ => xyGadgetEdges p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  unfold xyGadgetEdges offY
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) ?_
  have hr1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hr1) ?_
  have h2r : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * q.1.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by fun_prop
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp h2r) ?_
  let E := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
  have hN : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) E encUnary := by
    fun_prop
  have hr : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) E encUnary := by
    fun_prop
  have hu : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) E encUnary := by
    fun_prop
  have ht1 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) E encUnary := by
    fun_prop
  have ht2 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.2) E encUnary := by
    fun_prop
  have hlhs := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu hr) ht1)
  have hrhs := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hN hr)
        (ComputableInPolyTime.unary_mul' hu
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr))) ht2)
  exact hlhs.prod hrhs

private lemma computableInPolyTime_realBridgeEdges :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) =>
        realBridgeEdges p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encList (encPair encUnary encUnary)))
      (encList (encPair encNat encNat)) := by
  unfold realBridgeEdges offE
  let E0 := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encList (encPair encUnary encUnary))
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.2.length)
      E0 encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM) ?_
  let E1 := encPair E0 encUnary
  have hk1 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.2)
      E1 encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk1) ?_
  let E2 := encPair E1 encUnary
  have hp0 : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1) E2 E0 :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hN : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.1.1) E2 encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hp0))
  have hr : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.1.2) E2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hp0))
  have hk : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.2) E2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hp0)
  have hedges : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.2)
      E2 (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp hp0
  have hei : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.2) E2 encUnary :=
    ComputableInPolyTime.snd _ _
  have hget : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.2.getD q.1.2 (0, 0))
      E2 (encPair encUnary encUnary) :=
    ComputableInPolyTime.listGetDWithInput hedges hei (0, 0)
  have hu : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => (q.1.1.2.getD q.1.2 (0, 0)).1)
      E2 encUnary := (ComputableInPolyTime.fst _ _).comp hget
  have hv : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => (q.1.1.2.getD q.1.2 (0, 0)).2)
      E2 encUnary := (ComputableInPolyTime.snd _ _).comp hget
  have hw1 : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
        3 * q.1.1.1.1.1 * q.1.1.1.1.2 + 2 * (q.1.2 * q.1.1.1.2 + q.2)) E2 encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hN) hr)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hei hk) hj))
  have hw2 : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
        3 * q.1.1.1.1.1 * q.1.1.1.1.2 + 2 * (q.1.2 * q.1.1.1.2 + q.2) + 1) E2 encUnary :=
    ComputableInPolyTime.unary_add' hw1 (ComputableInPolyTime.const 1)
  have hhead := (ComputableInPolyTime.unary_to_binary.comp hw1).prod
    (ComputableInPolyTime.unary_to_binary.comp hw2)
  have hlist1 : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
        (List.range q.1.1.1.1.2).map fun t =>
          ((q.1.1.2.getD q.1.2 (0, 0)).1 * q.1.1.1.1.2 + t,
            3 * q.1.1.1.1.1 * q.1.1.1.1.2 + 2 * (q.1.2 * q.1.1.1.2 + q.2)))
      E2 (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hr) ?_
    have hf := ComputableInPolyTime.fst E2 encUnary
    have ht := ComputableInPolyTime.snd E2 encUnary
    exact (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hu.comp hf) (hr.comp hf)) ht)).prod
      (ComputableInPolyTime.unary_to_binary.comp (hw1.comp hf))
  have hlist2 : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
        (List.range q.1.1.1.1.2).map fun t =>
          ((q.1.1.2.getD q.1.2 (0, 0)).2 * q.1.1.1.1.2 + t,
            3 * q.1.1.1.1.1 * q.1.1.1.1.2 + 2 * (q.1.2 * q.1.1.1.2 + q.2) + 1))
      E2 (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hr) ?_
    have hf := ComputableInPolyTime.fst E2 encUnary
    have ht := ComputableInPolyTime.snd E2 encUnary
    exact (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hv.comp hf) (hr.comp hf)) ht)).prod
      (ComputableInPolyTime.unary_to_binary.comp (hw2.comp hf))
  exact ComputableInPolyTime.cons' hhead (ComputableInPolyTime.listAppend' hlist1 hlist2)

private lemma computableInPolyTime_dummyBridgeEdges :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × List ℕ =>
        dummyBridgeEdges p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
        (encList encUnary))
      (encList (encPair encNat encNat)) := by
  unfold dummyBridgeEdges offD
  let E0 := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
    (encList encUnary)
  have hD : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × List ℕ => p.2.length)
      E0 encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hD) ?_
  let E1 := encPair E0 encUnary
  have hk1 : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ => q.1.1.1.2) E1 encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk1) ?_
  let E2 := encPair E1 encUnary
  have hp0 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1) E2 E0 :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hN : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1.1.1) E2 encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp0)))
  have hr : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1.1.2) E2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp0)))
  have hk : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1.2) E2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp0))
  have hM : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.2) E2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hp0)
  have hdums : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2) E2 (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp hp0
  have hdi : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.2) E2 encUnary :=
    ComputableInPolyTime.snd _ _
  have hu : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2.getD q.1.2 0)
      E2 encUnary :=
    ComputableInPolyTime.listGetDWithInput hdums hdi 0
  have hd1 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
        3 * q.1.1.1.1.1.1 * q.1.1.1.1.1.2 + 2 * q.1.1.1.2 * q.1.1.1.1.2 +
          2 * (q.1.2 * q.1.1.1.1.2 + q.2)) E2 encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hN) hr)
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hM) hk))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hdi hk) hj))
  have hd2 := ComputableInPolyTime.unary_add' hd1 (ComputableInPolyTime.const 1)
  have hhead := (ComputableInPolyTime.unary_to_binary.comp hd1).prod
    (ComputableInPolyTime.unary_to_binary.comp hd2)
  have hlist : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.1.1.1.2).map fun t =>
          (q.1.1.2.getD q.1.2 0 * q.1.1.1.1.1.2 + t,
            3 * q.1.1.1.1.1.1 * q.1.1.1.1.1.2 + 2 * q.1.1.1.2 * q.1.1.1.1.2 +
              2 * (q.1.2 * q.1.1.1.1.2 + q.2)))
      E2 (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hr) ?_
    have hf := ComputableInPolyTime.fst E2 encUnary
    have ht := ComputableInPolyTime.snd E2 encUnary
    exact (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hu.comp hf) (hr.comp hf)) ht)).prod
      (ComputableInPolyTime.unary_to_binary.comp (hd1.comp hf))
  exact ComputableInPolyTime.cons' hhead hlist

/-- `h4GadgetGraph` is computable in deterministic polynomial time in `(ψ, p)` (`p` in unary). -/
theorem computableInPolyTime_h4GadgetGraph :
    ComputableInPolyTime (fun xp : CNF ℕ × ℕ => h4GadgetGraph xp.1 xp.2)
      (encPair encCNF encUnary) encGraph := by
  let E := encPair encCNF encUnary
  have hψ : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => xp.1) E encCNF :=
    ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => xp.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => xp.1.length) E encUnary :=
    (ComputableInPolyTime.length_list (encClause encNat)).comp hψ
  have hN : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => 3 * xp.1.length) E encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hm
  have hr : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => gadgetR xp.1.length xp.2) E encUnary := by
    have hcomp := computableInPolyTime_gadgetR.comp (hm.prod hp)
    have hfn :
        ((fun p : ℕ × ℕ => gadgetR p.1 p.2) ∘ fun xp : CNF ℕ × ℕ => (xp.1.length, xp.2)) =
        fun xp : CNF ℕ × ℕ => gadgetR xp.1.length xp.2 := by
      funext ⟨ψ, p⟩; rfl
    rw [← hfn]; exact hcomp
  have hk : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => gadgetK xp.1.length xp.2) E encUnary := by
    have hcomp := computableInPolyTime_gadgetK.comp (hm.prod hp)
    have hfn :
        ((fun p : ℕ × ℕ => gadgetK p.1 p.2) ∘ fun xp : CNF ℕ × ℕ => (xp.1.length, xp.2)) =
        fun xp : CNF ℕ × ℕ => gadgetK xp.1.length xp.2 := by
      funext ⟨ψ, p⟩; rfl
    rw [← hfn]; exact hcomp
  have hedges : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => conflictEdges xp.1)
      E (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_conflictEdges.comp hψ
  have hdums : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => conflictDummyList xp.1)
      E (encList encUnary) :=
    computableInPolyTime_conflictDummyList.comp hψ
  have hM : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => (conflictEdges xp.1).length) E encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hedges
  have hD : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => (conflictDummyList xp.1).length)
      E encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hdums
  have htotV : ComputableInPolyTime
      (fun xp : CNF ℕ × ℕ =>
        3 * (3 * xp.1.length) * gadgetR xp.1.length xp.2 +
          2 * (conflictEdges xp.1).length * gadgetK xp.1.length xp.2 +
          2 * (conflictDummyList xp.1).length * gadgetK xp.1.length xp.2)
      E encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hN) hr)
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hM) hk))
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hD) hk)
  have hverts : ComputableInPolyTime
      (fun xp : CNF ℕ × ℕ =>
        List.range (3 * (3 * xp.1.length) * gadgetR xp.1.length xp.2 +
          2 * (conflictEdges xp.1).length * gadgetK xp.1.length xp.2 +
          2 * (conflictDummyList xp.1).length * gadgetK xp.1.length xp.2))
      E (encList encNat) := by
    have h0 := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp htotV)
    simpa only [Function.comp_def, List.map_id'] using h0
  have he1 := computableInPolyTime_xyGadgetEdges.comp (hN.prod hr)
  have he2 := computableInPolyTime_realBridgeEdges.comp (((hN.prod hr).prod hk).prod hedges)
  have he3 := computableInPolyTime_dummyBridgeEdges.comp
    ((((hN.prod hr).prod hk).prod hM).prod hdums)
  have hallE := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' he1 he2) he3
  have hcomp := encGraph_mk_polyTime hverts hallE
  have hfn :
      (fun xp : CNF ℕ × ℕ =>
        Graph.mk
          (List.range (3 * (3 * xp.1.length) * gadgetR xp.1.length xp.2 +
            2 * (conflictEdges xp.1).length * gadgetK xp.1.length xp.2 +
            2 * (conflictDummyList xp.1).length * gadgetK xp.1.length xp.2))
          (((fun p : ℕ × ℕ => xyGadgetEdges p.1 p.2) ∘
              fun xp : CNF ℕ × ℕ => (3 * xp.1.length, gadgetR xp.1.length xp.2)) xp ++
            ((fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) =>
                realBridgeEdges p.1.1.1 p.1.1.2 p.1.2 p.2) ∘
              fun xp : CNF ℕ × ℕ =>
                (((3 * xp.1.length, gadgetR xp.1.length xp.2), gadgetK xp.1.length xp.2),
                  conflictEdges xp.1)) xp ++
            ((fun p : (((ℕ × ℕ) × ℕ) × ℕ) × List ℕ =>
                dummyBridgeEdges p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) ∘
              fun xp : CNF ℕ × ℕ =>
                ((((3 * xp.1.length, gadgetR xp.1.length xp.2), gadgetK xp.1.length xp.2),
                  (conflictEdges xp.1).length), conflictDummyList xp.1)) xp)) =
      fun xp : CNF ℕ × ℕ => h4GadgetGraph xp.1 xp.2 := by
    funext ⟨ψ, p⟩; rfl
  rw [← hfn]
  exact hcomp

end Papers.arxiv_2608_22290
