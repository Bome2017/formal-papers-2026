module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a conjecture
   concerning antipodal labelings for cycles", arXiv:2609.29477,
   https://arxiv.org/abs/2609.29477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_29477.Defs

/-!
# Quotient Cycle Projection, Antipodal Involution, and Closed Walk Metric Bounds

This module formalizes the quotient-cycle construction and metric length bounds from Section 2
(lines 238--406) of John M. Campbell, *"On a conjecture concerning antipodal labelings for cycles"*
(`arXiv:2609.29477`):

* `quotientProj`: the quotient mapping $\rho : V(C_{4k}) \to V(C_{2k})$ given by
  $\rho(v_j) = \overline{v}_{j \bmod 2k}$ (Equations (14)--(15), ,
  ).
* `antipodeMap`: the antipodal involution $\tau : V(C_{2k}) \to V(C_{2k})$ given by
  $\tau(\overline{v}_j) = \overline{v}_{(j + k) \bmod 2k}$ (Equation (16), ),
  together with Equations (17)--(19) and (34) (--,
  ).
* `OrderedAntipodalLabeling.ySeq`: the twisted sequence
  $y_i = \tau^{\lfloor i / 2 \rfloor}(\rho(x_i))$ (Equation (20), ), and
  Equations (21)--(28) (--).
* `OrderedAntipodalLabeling.wTuple` and `OrderedAntipodalLabeling.metW`: the closed tuple
  $W = (y_0, y_2, \ldots, y_{4k-2}, y_{4k-1}, y_{4k-3}, \ldots, y_1, y_0)$ (Equation (29),
  ), its metric length $\mathrm{met}(W)$, the upper bound
  $\mathrm{met}(W) \leq f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i$ (Equation (33),
  ), the vertex cardinality bound $|\{y_0, \ldots, y_{4k-1}\}| \geq k$
  (Equation (35), ), and the lower bound $\mathrm{met}(W) \geq 2k - 2$
  (Equation (36), ).
-/

public section

namespace Papers.arxiv_2609_29477

open SimpleGraph

variable {k : ℕ} [NeZero k]

theorem two_mul_pos : 0 < 2 * k := by
  have := NeZero.ne k
  omega

private theorem natDist_eq_add_sub'' (a b : ℕ) :
    Nat.dist a b = (a - b) + (b - a) := by
  rfl

/-! ## Quotient projection $\rho$ and antipodal involution $\tau$ on $\overline{C} = C_{2k}$ -/

/-- The quotient mapping $\rho : V(C_{4k}) \to V(C_{2k})$ defined by
$\rho(v_j) = \overline{v}_{j \bmod 2k}$ (Equations (14)--(15), ,
). -/
def quotientProj (u : Fin (4 * k)) : Fin (2 * k) :=
  ⟨u.val % (2 * k), Nat.mod_lt _ two_mul_pos⟩

theorem quotientProj_def (u : Fin (4 * k)) :
    quotientProj u = ⟨u.val % (2 * k), Nat.mod_lt _ two_mul_pos⟩ := by
  rfl

@[simp]
theorem val_quotientProj (u : Fin (4 * k)) :
    (quotientProj u).val = u.val % (2 * k) := by
  rfl

/-- The antipodal mapping $\tau : V(C_{2k}) \to V(C_{2k})$ defined by
$\tau(\overline{v}_j) = \overline{v}_{(j + k) \bmod 2k}$ (Equation (16), ). -/
def antipodeMap (z : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(z.val + k) % (2 * k), Nat.mod_lt _ two_mul_pos⟩

theorem antipodeMap_def (z : Fin (2 * k)) :
    antipodeMap z = ⟨(z.val + k) % (2 * k), Nat.mod_lt _ two_mul_pos⟩ := by
  rfl

@[simp]
theorem val_antipodeMap (z : Fin (2 * k)) :
    (antipodeMap z).val = (z.val + k) % (2 * k) := by
  rfl

theorem val_antipodeMap_eq_ite (z : Fin (2 * k)) :
    (antipodeMap z).val = if z.val < k then z.val + k else z.val - k := by
  have hz : z.val < 2 * k := z.isLt
  rw [val_antipodeMap]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt (by omega)
  · have hsum : z.val + k = (z.val - k) + 1 * (2 * k) := by omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- $\tau$ is an involution on $V(C_{2k})$ (Section 2, line 284). -/
@[simp]
theorem antipodeMap_antipodeMap (z : Fin (2 * k)) :
    antipodeMap (antipodeMap z) = z := by
  ext
  have hz : z.val < 2 * k := z.isLt
  rw [val_antipodeMap_eq_ite, val_antipodeMap_eq_ite]
  split_ifs <;> omega

theorem antipodeMap_involutive : Function.Involutive (antipodeMap (k := k)) :=
  antipodeMap_antipodeMap

/-- Equation (34): $\tau(z) \neq z$ for every $z \in V(C_{2k})$. -/
theorem antipodeMap_ne_self (z : Fin (2 * k)) :
    antipodeMap z ≠ z := by
  intro h
  have hval : (antipodeMap z).val = z.val := congrArg Fin.val h
  have hz : z.val < 2 * k := z.isLt
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [val_antipodeMap_eq_ite] at hval
  split_ifs at hval <;> omega

/-- $\tau$ is an isometry of $\overline{C} = C_{2k}$:
$\overline{d}(\tau(u), \tau(v)) = \overline{d}(u, v)$ (Section 2, lines 286--290). -/
theorem dist_antipodeMap (u v : Fin (2 * k)) :
    (cycleGraph (2 * k)).dist (antipodeMap u) (antipodeMap v) =
      (cycleGraph (2 * k)).dist u v := by
  have hu : u.val < 2 * k := u.isLt
  have hv : v.val < 2 * k := v.isLt
  rw [dist_cycleGraph_eq_min_natDist, dist_cycleGraph_eq_min_natDist,
    val_antipodeMap_eq_ite, val_antipodeMap_eq_ite, natDist_eq_add_sub'', natDist_eq_add_sub'']
  split_ifs <;> omega

theorem dist_antipodeMap_iterate (m : ℕ) (u v : Fin (2 * k)) :
    (cycleGraph (2 * k)).dist ((antipodeMap^[m]) u) ((antipodeMap^[m]) v) =
      (cycleGraph (2 * k)).dist u v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dist_antipodeMap, ih]

/-- For any $u, v \in V(C_{2k})$, $\overline{d}(u, \tau(v)) = k - \overline{d}(u, v)$
(Section 2, lines 266--268). -/
theorem dist_antipodeMap_right (u v : Fin (2 * k)) :
    (cycleGraph (2 * k)).dist u (antipodeMap v) = k - (cycleGraph (2 * k)).dist u v := by
  have hu : u.val < 2 * k := u.isLt
  have hv : v.val < 2 * k := v.isLt
  rw [dist_cycleGraph_eq_min_natDist, dist_cycleGraph_eq_min_natDist,
    val_antipodeMap_eq_ite, natDist_eq_add_sub'', natDist_eq_add_sub'']
  split_ifs <;> omega

/-- Equation (17):
$\overline{d}(\rho(u), \rho(v)) = \min\{d(u, v), 2k - d(u, v)\}$ for all $u, v \in V(C_{4k})$. -/
theorem dist_quotientProj (u v : Fin (4 * k)) :
    (cycleGraph (2 * k)).dist (quotientProj u) (quotientProj v) =
      min ((cycleGraph (4 * k)).dist u v) (2 * k - (cycleGraph (4 * k)).dist u v) := by
  let ru := u.val % (2 * k)
  let rv := v.val % (2 * k)
  have hru : ru < 2 * k := Nat.mod_lt _ two_mul_pos
  have hrv : rv < 2 * k := Nat.mod_lt _ two_mul_pos
  obtain ⟨cu, hcu_lt, hu_eq⟩ : ∃ cu < 2, u.val = cu * (2 * k) + ru := by
    refine ⟨u.val / (2 * k), Nat.div_lt_of_lt_mul (by have := u.isLt; omega), ?_⟩
    have h := Nat.div_add_mod u.val (2 * k)
    dsimp [ru]
    linarith
  obtain ⟨cv, hcv_lt, hv_eq⟩ : ∃ cv < 2, v.val = cv * (2 * k) + rv := by
    refine ⟨v.val / (2 * k), Nat.div_lt_of_lt_mul (by have := v.isLt; omega), ?_⟩
    have h := Nat.div_add_mod v.val (2 * k)
    dsimp [rv]
    linarith
  have hcu : cu = 0 ∨ cu = 1 := by omega
  have hcv : cv = 0 ∨ cv = 1 := by omega
  rw [dist_cycleGraph_eq_min_natDist, dist_cycleGraph_eq_min_natDist,
    val_quotientProj, val_quotientProj]
  change min (Nat.dist ru rv) (2 * k - Nat.dist ru rv) =
    min (min (Nat.dist u.val v.val) (4 * k - Nat.dist u.val v.val))
      (2 * k - min (Nat.dist u.val v.val) (4 * k - Nat.dist u.val v.val))
  rw [hu_eq, hv_eq, natDist_eq_add_sub'', natDist_eq_add_sub'']
  rcases hcu with rfl | rfl <;> rcases hcv with rfl | rfl <;> omega

/-- Equation (18):
$\overline{d}(\rho(u), \tau(\rho(v))) = |k - d(u, v)|$ for all $u, v \in V(C_{4k})$. -/
theorem dist_quotientProj_antipodeMap (u v : Fin (4 * k)) :
    (cycleGraph (2 * k)).dist (quotientProj u) (antipodeMap (quotientProj v)) =
      Nat.dist k ((cycleGraph (4 * k)).dist u v) := by
  have hd : (cycleGraph (4 * k)).dist u v ≤ 2 * k := by
    have h := dist_cycleGraph_le_half u v
    omega
  rw [dist_antipodeMap_right, dist_quotientProj, natDist_eq_add_sub'']
  omega

/-- Equation (19):
$\overline{d}(\rho(u), \rho(v)) \leq 2k - d(u, v)$ for all $u, v \in V(C_{4k})$. -/
theorem dist_quotientProj_le_two_mul_sub_dist (u v : Fin (4 * k)) :
    (cycleGraph (2 * k)).dist (quotientProj u) (quotientProj v) ≤
      2 * k - (cycleGraph (4 * k)).dist u v := by
  rw [dist_quotientProj]
  exact min_le_right _ _

/-! ## Twisted vertex sequence $y_i$ and endpoint/step bounds -/

namespace OrderedAntipodalLabeling

variable (L : OrderedAntipodalLabeling k)

/-- The twisted vertex sequence $y_i = \tau^{\lfloor i / 2 \rfloor}(\rho(x_i)) \in V(C_{2k})$
(Equation (20), ). -/
def ySeq (i : ℕ) : Fin (2 * k) :=
  (antipodeMap^[i / 2]) (quotientProj (L.vx i))

theorem ySeq_def (i : ℕ) :
    L.ySeq i = (antipodeMap^[i / 2]) (quotientProj (L.vx i)) := by
  rfl

/-- Equation (21):
$\overline{d}(y_i, y_{i+2}) \leq \varepsilon_i$ for all $i \in \{0, 1, \ldots, 4k - 3\}$. -/
theorem dist_ySeq_add_two_le_epsilonStep {i : ℕ} (hi : i < 4 * k - 2) :
    (cycleGraph (2 * k)).dist (L.ySeq i) (L.ySeq (i + 2)) ≤ L.epsilonStep i := by
  have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
  have hy2 : L.ySeq (i + 2) =
      (antipodeMap^[i / 2]) (antipodeMap (quotientProj (L.vx (i + 2)))) := by
    rw [ySeq_def, hdiv, Function.iterate_succ_apply]
  rw [ySeq_def, hy2, dist_antipodeMap_iterate, dist_quotientProj_antipodeMap]
  exact L.natDist_k_dist_add_two_le_epsilonStep hi

/-- Equation (22):
$\overline{d}(y_0, y_1) = \overline{d}(\rho(x_0), \rho(x_1))$. -/
theorem dist_ySeq_zero_one :
    (cycleGraph (2 * k)).dist (L.ySeq 0) (L.ySeq 1) =
      (cycleGraph (2 * k)).dist (quotientProj (L.vx 0)) (quotientProj (L.vx 1)) := by
  rfl

/-- Equation (23):
$\overline{d}(y_0, y_1) \leq 2k - d_0 \leq f_0$. -/
theorem dist_ySeq_zero_one_le_fStep_zero :
    (cycleGraph (2 * k)).dist (L.ySeq 0) (L.ySeq 1) ≤ L.fStep 0 := by
  have h1 := dist_quotientProj_le_two_mul_sub_dist (L.vx 0) (L.vx 1)
  have h2 := L.two_mul_sub_dStep_le_fStep (i := 0) (by have := L.hk_pos; omega)
  rw [dist_ySeq_zero_one]
  rw [dStep_def] at h2
  exact h1.trans h2

/-- Equation (26):
$\overline{d}(y_{4k-2}, y_{4k-1}) = \overline{d}(\rho(x_{4k-2}), \rho(x_{4k-1}))$. -/
theorem dist_ySeq_last_pair :
    (cycleGraph (2 * k)).dist (L.ySeq (4 * k - 2)) (L.ySeq (4 * k - 1)) =
      (cycleGraph (2 * k)).dist (quotientProj (L.vx (4 * k - 2)))
        (quotientProj (L.vx (4 * k - 1))) := by
  have h1 : (4 * k - 2) / 2 = 2 * k - 1 := by
    have := L.hk_pos
    omega
  have h2 : (4 * k - 1) / 2 = 2 * k - 1 := by
    have := L.hk_pos
    omega
  rw [ySeq_def, ySeq_def, h1, h2, dist_antipodeMap_iterate]

/-- Equation (28):
$\overline{d}(y_{4k-2}, y_{4k-1}) \leq f_{4k-2}$. -/
theorem dist_ySeq_last_pair_le_fStep :
    (cycleGraph (2 * k)).dist (L.ySeq (4 * k - 2)) (L.ySeq (4 * k - 1)) ≤
      L.fStep (4 * k - 2) := by
  have hk : 0 < k := L.hk_pos
  have h1 := dist_quotientProj_le_two_mul_sub_dist (L.vx (4 * k - 2)) (L.vx (4 * k - 1))
  have h2 := L.two_mul_sub_dStep_le_fStep (i := 4 * k - 2) (by omega)
  rw [dStep_def] at h2
  have hidx : 4 * k - 2 + 1 = 4 * k - 1 := by omega
  rw [hidx] at h2
  rw [L.dist_ySeq_last_pair]
  exact h1.trans h2

/-! ## Closed tuple $W$ and upper bound on metric length $\mathrm{met}(W)$ -/

/-- The closed tuple
$W = (y_0, y_2, \ldots, y_{4k-2}, y_{4k-1}, y_{4k-3}, \ldots, y_1, y_0)$
of length $4k + 1$ in $V(C_{2k})$ (Equation (29), ). -/
def wTuple (t : ℕ) : Fin (2 * k) :=
  if t < 2 * k then
    L.ySeq (2 * t)
  else if t < 4 * k then
    L.ySeq (2 * (4 * k - 1 - t) + 1)
  else
    L.ySeq 0

theorem wTuple_def (t : ℕ) :
    L.wTuple t =
      if t < 2 * k then L.ySeq (2 * t)
      else if t < 4 * k then L.ySeq (2 * (4 * k - 1 - t) + 1)
      else L.ySeq 0 := by
  rfl

@[simp]
theorem wTuple_zero : L.wTuple 0 = L.ySeq 0 := by
  have h : 0 < 2 * k := two_mul_pos
  rw [wTuple_def]
  split_ifs
  rfl

@[simp]
theorem wTuple_four_mul : L.wTuple (4 * k) = L.ySeq 0 := by
  rw [wTuple_def]
  split_ifs <;> first | rfl | omega

theorem wTuple_of_lt_two_mul {t : ℕ} (ht : t < 2 * k) :
    L.wTuple t = L.ySeq (2 * t) := by
  simp [wTuple_def, ht]

theorem wTuple_of_two_mul_le_of_lt {t : ℕ} (ht1 : 2 * k ≤ t) (ht2 : t < 4 * k) :
    L.wTuple t = L.ySeq (2 * (4 * k - 1 - t) + 1) := by
  have hnot : ¬ t < 2 * k := by omega
  simp [wTuple_def, hnot, ht2]

/-- The **metric length** $\mathrm{met}(W)$ of the closed tuple $W$, defined as the sum of
distances $\overline{d}$ in $C_{2k}$ between consecutive entries of $W$
(Section 2, lines 343--344). -/
noncomputable def metW : ℕ :=
  ∑ t ∈ Finset.range (4 * k), (cycleGraph (2 * k)).dist (L.wTuple t) (L.wTuple (t + 1))

theorem metW_def :
    L.metW =
      ∑ t ∈ Finset.range (4 * k), (cycleGraph (2 * k)).dist (L.wTuple t) (L.wTuple (t + 1)) := by
  rfl

private theorem sum_even_odd_ySeq_le_sum_epsilonStep :
    ∀ m ≤ 2 * k - 1,
      (∑ j ∈ Finset.range m, (cycleGraph (2 * k)).dist (L.ySeq (2 * j)) (L.ySeq (2 * j + 2))) +
        (∑ j ∈ Finset.range m,
          (cycleGraph (2 * k)).dist (L.ySeq (2 * j + 3)) (L.ySeq (2 * j + 1))) ≤
        ∑ i ∈ Finset.range (2 * m), L.epsilonStep i := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ 2 * k - 1 := by omega
    have h1 := ih hm'
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have heven := L.dist_ySeq_add_two_le_epsilonStep (i := 2 * m) (by omega)
    have hodd := L.dist_ySeq_add_two_le_epsilonStep (i := 2 * m + 1) (by omega)
    rw [SimpleGraph.dist_comm (u := L.ySeq (2 * m + 3)) (v := L.ySeq (2 * m + 1))]
    change (cycleGraph (2 * k)).dist (L.ySeq (2 * m + 1)) (L.ySeq (2 * m + 3)) ≤
      L.epsilonStep (2 * m + 1) at hodd
    omega

/-- Equation (33):
$\mathrm{met}(W) \leq f_0 + f_{4k-2} + \sum_{i=0}^{4k-3} \varepsilon_i$. -/
theorem metW_le :
    L.metW ≤ L.fStep 0 + L.fStep (4 * k - 2) +
      ∑ i ∈ Finset.range (4 * k - 2), L.epsilonStep i := by
  have hk : 0 < k := L.hk_pos
  have hsplit1 : Finset.range (4 * k) = Finset.range ((4 * k - 1) + 1) := by
    congr 1
    omega
  have hlast_step :
      (cycleGraph (2 * k)).dist (L.wTuple (4 * k - 1)) (L.wTuple (4 * k - 1 + 1)) =
        (cycleGraph (2 * k)).dist (L.ySeq 0) (L.ySeq 1) := by
    rw [L.wTuple_of_two_mul_le_of_lt (by omega) (by omega),
      show 4 * k - 1 + 1 = 4 * k by omega, L.wTuple_four_mul,
      show 2 * (4 * k - 1 - (4 * k - 1)) + 1 = 1 by omega,
      SimpleGraph.dist_comm]
  have hsplit2 :
      ∑ t ∈ Finset.range (4 * k - 1),
          (cycleGraph (2 * k)).dist (L.wTuple t) (L.wTuple (t + 1)) =
        (∑ t ∈ Finset.range (2 * k),
            (cycleGraph (2 * k)).dist (L.wTuple t) (L.wTuple (t + 1))) +
          ∑ j ∈ Finset.range (2 * k - 1),
            (cycleGraph (2 * k)).dist (L.wTuple (2 * k + j)) (L.wTuple (2 * k + j + 1)) := by
    have hlen : Finset.range (4 * k - 1) = Finset.range (2 * k + (2 * k - 1)) := by
      congr 1
      omega
    rw [hlen, Finset.sum_range_add]
  have hfirst_half :
      ∑ t ∈ Finset.range (2 * k),
          (cycleGraph (2 * k)).dist (L.wTuple t) (L.wTuple (t + 1)) =
        (∑ j ∈ Finset.range (2 * k - 1),
            (cycleGraph (2 * k)).dist (L.ySeq (2 * j)) (L.ySeq (2 * j + 2))) +
          (cycleGraph (2 * k)).dist (L.ySeq (4 * k - 2)) (L.ySeq (4 * k - 1)) := by
    have hsplit3 : Finset.range (2 * k) = Finset.range ((2 * k - 1) + 1) := by
      congr 1
      omega
    rw [hsplit3, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [L.wTuple_of_lt_two_mul (by omega), L.wTuple_of_lt_two_mul (by omega),
        show 2 * (j + 1) = 2 * j + 2 by omega]
    · rw [L.wTuple_of_lt_two_mul (by omega),
        L.wTuple_of_two_mul_le_of_lt (by omega) (by omega),
        show 2 * (2 * k - 1) = 4 * k - 2 by omega,
        show 2 * (4 * k - 1 - (2 * k - 1 + 1)) + 1 = 4 * k - 1 by omega]
  have hsecond_half :
      ∑ j ∈ Finset.range (2 * k - 1),
          (cycleGraph (2 * k)).dist (L.wTuple (2 * k + j)) (L.wTuple (2 * k + j + 1)) =
        ∑ j ∈ Finset.range (2 * k - 1),
          (cycleGraph (2 * k)).dist (L.ySeq (2 * j + 3)) (L.ySeq (2 * j + 1)) := by
    have hrew :
        ∑ j ∈ Finset.range (2 * k - 1),
            (cycleGraph (2 * k)).dist (L.wTuple (2 * k + j)) (L.wTuple (2 * k + j + 1)) =
          ∑ j ∈ Finset.range (2 * k - 1),
            (cycleGraph (2 * k)).dist (L.ySeq (2 * (2 * k - 2 - j) + 3))
              (L.ySeq (2 * (2 * k - 2 - j) + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [L.wTuple_of_two_mul_le_of_lt (by omega) (by omega),
        L.wTuple_of_two_mul_le_of_lt (by omega) (by omega),
        show 2 * (4 * k - 1 - (2 * k + j)) + 1 = 2 * (2 * k - 2 - j) + 3 by omega,
        show 2 * (4 * k - 1 - (2 * k + j + 1)) + 1 = 2 * (2 * k - 2 - j) + 1 by omega]
    rw [hrew, ← Finset.sum_range_reflect (fun j ↦
      (cycleGraph (2 * k)).dist (L.ySeq (2 * j + 3)) (L.ySeq (2 * j + 1))) (2 * k - 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : 2 * k - 1 - 1 - j = 2 * k - 2 - j := by omega
    rw [hsub]
  have hmet_eq :
      L.metW =
        (∑ j ∈ Finset.range (2 * k - 1),
            (cycleGraph (2 * k)).dist (L.ySeq (2 * j)) (L.ySeq (2 * j + 2))) +
          (cycleGraph (2 * k)).dist (L.ySeq (4 * k - 2)) (L.ySeq (4 * k - 1)) +
          (∑ j ∈ Finset.range (2 * k - 1),
            (cycleGraph (2 * k)).dist (L.ySeq (2 * j + 3)) (L.ySeq (2 * j + 1))) +
          (cycleGraph (2 * k)).dist (L.ySeq 0) (L.ySeq 1) := by
    rw [metW_def, hsplit1, Finset.sum_range_succ, hsplit2, hlast_step, hfirst_half, hsecond_half]
  rw [hmet_eq]
  have heps := L.sum_even_odd_ySeq_le_sum_epsilonStep (2 * k - 1) (le_refl _)
  rw [show 2 * (2 * k - 1) = 4 * k - 2 by omega] at heps
  have hend1 := L.dist_ySeq_zero_one_le_fStep_zero
  have hend2 := L.dist_ySeq_last_pair_le_fStep
  omega

/-! ## Distinct vertices in $W$ and lower bound $\mathrm{met}(W) \geq 2k - 2$ -/

/-- The set $\{y_i : i \in \{0, 1, \ldots, 4k - 1\}\}$ of vertices of $\overline{C} = C_{2k}$
visited by the sequence $y_i$ (Equation (35), ). -/
def yFinset : Finset (Fin (2 * k)) :=
  (Finset.range (4 * k)).image L.ySeq

theorem yFinset_def :
    L.yFinset = (Finset.range (4 * k)).image L.ySeq := by
  rfl

/-- Every vertex in `L.yFinset` is visited by the closed tuple $W$
(Section 2, lines 391--392). -/
theorem image_wTuple_eq_yFinset :
    (Finset.range (4 * k)).image L.wTuple = L.yFinset := by
  have hk : 0 < k := L.hk_pos
  ext z
  simp only [yFinset_def, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases ht2 : t < 2 * k
    · refine ⟨2 * t, by omega, (L.wTuple_of_lt_two_mul ht2).symm⟩
    · refine ⟨2 * (4 * k - 1 - t) + 1, by omega,
        (L.wTuple_of_two_mul_le_of_lt (by omega) ht).symm⟩
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.even_or_odd' i with ⟨t, rfl | rfl⟩
    · refine ⟨t, by omega, L.wTuple_of_lt_two_mul (by omega)⟩
    · refine ⟨4 * k - 1 - t, by omega, ?_⟩
      rw [L.wTuple_of_two_mul_le_of_lt (by omega) (by omega),
        show 4 * k - 1 - (4 * k - 1 - t) = t by omega]

private theorem mod_k_antipodeMap_iterate (m : ℕ) (z : Fin (2 * k)) :
    ((antipodeMap^[m]) z).val % k = z.val % k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', val_antipodeMap]
    have hmod : ((antipodeMap^[m] z).val + k) % (2 * k) % k =
        ((antipodeMap^[m] z).val + k) % k :=
      Nat.mod_mod_of_dvd _ ⟨2, by ring⟩
    rw [hmod, Nat.add_mod_right, ih]

private theorem vx_mod_k_eq_of_ySeq_eq {i : ℕ} {z : Fin (2 * k)} (hy : L.ySeq i = z) :
    (L.vx i).val % k = z.val % k := by
  rw [← hy, ySeq_def, mod_k_antipodeMap_iterate, val_quotientProj]
  exact (Nat.mod_mod_of_dvd (L.vx i).val ⟨2, by ring⟩).symm

/-- Equation (35):
$|\{y_i : i \in \{0, 1, \ldots, 4k - 1\}\}| \geq \frac{4k}{4} = k$. -/
theorem k_le_card_yFinset :
    k ≤ L.yFinset.card := by
  have hk : 0 < k := L.hk_pos
  rw [yFinset_def]
  have hfib : ∀ z ∈ (Finset.range (4 * k)).image L.ySeq,
      ((Finset.range (4 * k)).filter (fun i ↦ L.ySeq i = z)).card ≤ 4 := by
    intro z _
    let S := (Finset.range (4 * k)).filter (fun i ↦ L.ySeq i = z)
    let g : ℕ → ℕ := fun i ↦ (L.vx i).val / k
    have hg_maps : ∀ i ∈ S, g i ∈ Finset.range 4 := by
      intro i _
      rw [Finset.mem_range]
      have hv : (L.vx i).val < k * 4 := by
        have := (L.vx i).isLt
        omega
      exact Nat.div_lt_of_lt_mul hv
    have hg_inj : Set.InjOn g S := by
      intro i₁ hi₁ i₂ hi₂ hgi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have hm1 := L.vx_mod_k_eq_of_ySeq_eq hi₁.2
      have hm2 := L.vx_mod_k_eq_of_ySeq_eq hi₂.2
      have hd1 := Nat.div_add_mod (L.vx i₁).val k
      have hd2 := Nat.div_add_mod (L.vx i₂).val k
      dsimp [g] at hgi
      rw [hgi, hm1, ← hm2] at hd1
      have hval : (L.vx i₁).val = (L.vx i₂).val := hd1.symm.trans hd2
      exact L.vx_injective hi₁.1 hi₂.1 (Fin.ext hval)
    have hcard := Finset.card_le_card_of_injOn g hg_maps hg_inj
    simpa using hcard
  have hmul := Finset.card_le_mul_card_image (Finset.range (4 * k)) 4 hfib
  rw [Finset.card_range] at hmul
  omega

/-- The set of cut shifts $s \in \mathrm{Fin}(2k)$ for which the linear distance between
$u - s$ and $v - s$ exceeds the cycle distance $\overline{d}(u, v)$. -/
private noncomputable def badShifts (u v : Fin (2 * k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun s : Fin (2 * k) ↦
    (cycleGraph (2 * k)).dist u v < Nat.dist (u - s).val (v - s).val

omit [NeZero k] in
private theorem badShifts_comm (u v : Fin (2 * k)) :
    badShifts (k := k) u v = badShifts v u := by
  ext s
  simp only [badShifts, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.dist_comm, Nat.dist_comm]

private theorem card_badShifts_le_of_le {u v : Fin (2 * k)}
    (huv : (v - u).val ≤ (u - v).val) :
    (badShifts u v).card ≤ (cycleGraph (2 * k)).dist u v := by
  have hd : (cycleGraph (2 * k)).dist u v = (v - u).val := by
    rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def, min_eq_left huv]
  rw [hd]
  let g : Fin (2 * k) → ℕ := fun s ↦ 2 * k - 1 - (u - s).val
  have hg_maps : ∀ s ∈ badShifts u v, g s ∈ Finset.range (v - u).val := by
    intro s hs
    simp only [badShifts, Finset.mem_filter, Finset.mem_univ, true_and, hd] at hs
    rw [Finset.mem_range]
    have hus : (u - s).val < 2 * k := (u - s).isLt
    have hvs_eq : v - s = (u - s) + (v - u) := by abel
    have hlow : 2 * k - (v - u).val ≤ (u - s).val := by
      by_contra hlt
      have hval : (v - s).val = (u - s).val + (v - u).val := by
        rw [hvs_eq]
        change ((u - s).val + (v - u).val) % (2 * k) = (u - s).val + (v - u).val
        exact Nat.mod_eq_of_lt (by omega)
      rw [hval, natDist_eq_add_sub''] at hs
      omega
    dsimp [g]
    omega
  have hg_inj : Set.InjOn g (badShifts u v) := by
    intro s₁ _ s₂ _ hgs
    dsimp [g] at hgs
    have h1 : (u - s₁).val < 2 * k := (u - s₁).isLt
    have h2 : (u - s₂).val < 2 * k := (u - s₂).isLt
    have heq : u - s₁ = u - s₂ := Fin.ext (by omega)
    have : s₁ = u - (u - s₁) := by abel
    rw [this, heq]
    abel
  have hcard := Finset.card_le_card_of_injOn g hg_maps hg_inj
  rwa [Finset.card_range] at hcard

private theorem card_badShifts_le (u v : Fin (2 * k)) :
    (badShifts u v).card ≤ (cycleGraph (2 * k)).dist u v := by
  rcases le_total (v - u).val (u - v).val with h | h
  · exact card_badShifts_le_of_le h
  · rw [badShifts_comm, SimpleGraph.dist_comm]
    exact card_badShifts_le_of_le h

private theorem natDist_le_sum_Ico (c : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    Nat.dist (c a) (c b) ≤ ∑ t ∈ Finset.Ico a b, Nat.dist (c t) (c (t + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp [Nat.dist_self]
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have htri : Nat.dist (c a) (c (b + 1)) ≤
        Nat.dist (c a) (c b) + Nat.dist (c b) (c (b + 1)) := by
      rw [natDist_eq_add_sub'', natDist_eq_add_sub'', natDist_eq_add_sub'']
      omega
    exact htri.trans (Nat.add_le_add_right ih _)

private theorem two_mul_natDist_le_sum_range_of_closed (c : ℕ → ℕ) {m t₁ t₂ : ℕ}
    (hclosed : c m = c 0) (ht₁ : t₁ ≤ m) (ht₂ : t₂ ≤ m) :
    2 * Nat.dist (c t₁) (c t₂) ≤ ∑ t ∈ Finset.range m, Nat.dist (c t) (c (t + 1)) := by
  have haux : ∀ a b, a ≤ b → b ≤ m →
      2 * Nat.dist (c a) (c b) ≤ ∑ t ∈ Finset.range m, Nat.dist (c t) (c (t + 1)) := by
    intro a b hab hbm
    have h1 := natDist_le_sum_Ico c (Nat.zero_le a)
    have h2 := natDist_le_sum_Ico c hab
    have h3 := natDist_le_sum_Ico c hbm
    rw [hclosed] at h3
    have hsplit1 := Finset.sum_Ico_consecutive (fun t ↦ Nat.dist (c t) (c (t + 1)))
      (Nat.zero_le a) hab
    have hsplit2 := Finset.sum_Ico_consecutive (fun t ↦ Nat.dist (c t) (c (t + 1)))
      (Nat.zero_le b) hbm
    rw [Finset.range_eq_Ico, ← hsplit2, ← hsplit1]
    rw [natDist_eq_add_sub''] at h1 h2 h3 ⊢
    omega
  rcases le_total t₁ t₂ with h | h
  · exact haux t₁ t₂ h ht₂
  · rw [Nat.dist_comm]
    exact haux t₂ t₁ h ht₁

/-- Equation (36):
$\mathrm{met}(W) \geq 2k - 2$. -/
theorem two_mul_sub_two_le_metW :
    2 * k - 2 ≤ L.metW := by
  have hk : 0 < k := L.hk_pos
  by_cases hbig : 2 * k ≤ L.metW
  · omega
  · push Not at hbig
    let B : Finset (Fin (2 * k)) :=
      (Finset.range (4 * k)).biUnion fun t ↦ badShifts (L.wTuple t) (L.wTuple (t + 1))
    have hB_card : B.card < (Finset.univ : Finset (Fin (2 * k))).card := by
      have h1 : B.card ≤
          ∑ t ∈ Finset.range (4 * k), (badShifts (L.wTuple t) (L.wTuple (t + 1))).card :=
        Finset.card_biUnion_le
      have h2 : ∑ t ∈ Finset.range (4 * k), (badShifts (L.wTuple t) (L.wTuple (t + 1))).card ≤
          L.metW := by
        rw [metW_def]
        exact Finset.sum_le_sum fun t _ ↦ card_badShifts_le (L.wTuple t) (L.wTuple (t + 1))
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (h1.trans h2) hbig
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_card
    let c : ℕ → ℕ := fun t ↦ (L.wTuple t - s).val
    have hc_step : ∀ t < 4 * k,
        Nat.dist (c t) (c (t + 1)) ≤
          (cycleGraph (2 * k)).dist (L.wTuple t) (L.wTuple (t + 1)) := by
      intro t ht
      have hnot : s ∉ badShifts (L.wTuple t) (L.wTuple (t + 1)) := by
        intro hmem
        exact hs (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, hmem⟩)
      simp only [badShifts, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    have hc_closed : c (4 * k) = c 0 := by
      dsimp [c]
      rw [L.wTuple_four_mul, L.wTuple_zero]
    let C : Finset ℕ := (Finset.range (4 * k)).image c
    have hC_ne : C.Nonempty := by
      refine ⟨c 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    have hC_card : k ≤ C.card := by
      have hmap : C = L.yFinset.image (fun z : Fin (2 * k) ↦ (z - s).val) := by
        dsimp [C, c]
        rw [← L.image_wTuple_eq_yFinset, Finset.image_image]
        rfl
      have hinj : Set.InjOn (fun z : Fin (2 * k) ↦ (z - s).val) L.yFinset := by
        intro z₁ _ z₂ _ hz
        have hfin : z₁ - s = z₂ - s := Fin.ext hz
        have : z₁ = (z₁ - s) + s := by abel
        rw [this, hfin]
        abel
      rw [hmap, Finset.card_image_of_injOn hinj]
      exact L.k_le_card_yFinset
    let cmin := C.min' hC_ne
    let cmax := C.max' hC_ne
    have hC_sub : C ⊆ Finset.Icc cmin cmax := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨C.min'_le x hx, C.le_max' x hx⟩
    have hcard_Icc : C.card ≤ cmax - cmin + 1 := by
      have h := Finset.card_le_card hC_sub
      rw [Nat.card_Icc] at h
      have hle : cmin ≤ cmax := C.min'_le cmax (C.max'_mem hC_ne)
      omega
    obtain ⟨t₁, ht₁, hct₁⟩ := Finset.mem_image.mp (C.min'_mem hC_ne)
    obtain ⟨t₂, ht₂, hct₂⟩ := Finset.mem_image.mp (C.max'_mem hC_ne)
    rw [Finset.mem_range] at ht₁ ht₂
    have hdist_min_max : k - 1 ≤ Nat.dist (c t₁) (c t₂) := by
      rw [hct₁, hct₂, natDist_eq_add_sub'']
      omega
    have hclosed_bound := two_mul_natDist_le_sum_range_of_closed c hc_closed
      (le_of_lt ht₁) (le_of_lt ht₂)
    have hsum_le : ∑ t ∈ Finset.range (4 * k), Nat.dist (c t) (c (t + 1)) ≤ L.metW := by
      rw [metW_def]
      exact Finset.sum_le_sum fun t ht ↦ hc_step t (Finset.mem_range.mp ht)
    omega

end OrderedAntipodalLabeling

end Papers.arxiv_2609_29477
