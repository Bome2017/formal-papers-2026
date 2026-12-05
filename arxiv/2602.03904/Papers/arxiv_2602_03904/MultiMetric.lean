module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debjyoti Chatterjee, Shashi Bajaj
   Mukherjee, "Frequency Sensitive Duplicate Detection Using Multi-Metric Spaces",
   arXiv:2602.03904 (v1), https://arxiv.org/abs/2602.03904. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03904.Multisets
public import Papers.arxiv_2602_03904.MultiReal
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Multi-Metric Spaces and Multi-Metric Topology

Formalizes multi-metric spaces $(M, d)$, concrete multi-metric constructions (Examples 1 and 2),
open balls $B_d(P_x^i, R_r^k)$, open submultisets $\tau_d$, and the theorem that $\tau_d$ forms a
topology on submultisets of $M$ (and induces a topology on $M_{pt}$) from Section 5 of Chatterjee
and Mukherjee, *Frequency Sensitive Duplicate Detection Using Multi-Metric Spaces*
(`arXiv:2602.03904v1`).

## Main declarations

- `MultiMetric`: multi-metric $d : M_{pt} \times M_{pt} \to m(\mathbb{R}^+)$ on a bounded
  multiset $M \in [X]^w$ over a nonempty carrier $X$.
- `discreteMultiMetric`: Example 1 (`main.tex:341-361`) on `Fin 3` with multiplicity bound `5`.
- `metricSpaceLiftMultiMetric` and `realLiftMultiMetric`: Example 2 (`main.tex:363-381`)
  lifting any classical metric space $(X, \rho)$ (and specifically $(\mathbb{R}, |\cdot|)$ with
  bound `7`) via $d(P_x^i, P_y^j) = R_{\rho(x,y)}^{|i-j|}$.
- `openBall`, `self_mem_openBall`, `self_mem_openBall_of_pos_val`, `openBall_zero`, and
  `openBall_ofNatMult_one`: open ball $B_d(P_x^i, R_r^k) = \{q \in M_{pt} : d(p, q) < R_r^k\}$,
  center membership, and boundary sharpness at $R_0^0$ and $R_0^1$.
- `SubMset`, `subMsetPoints`, and `IsOpenSubMset`: open submultisets $\tau_d$ of $(M, d)$.
- `isOpenSubMset_empty`, `isOpenSubMset_full`, `isOpenSubMset_iUnion`, `isOpenSubMset_inter`,
  `isOpenSubMset_listInter`, and `multiMetricPointTopology`: Section 5.1 Theorem
  (`main.tex:422-498`) proving that $\tau_d$ satisfies all topology axioms.
- `discreteMultiMetric_dist_witness` and `realLiftMultiMetric_nontrivial_topology`: non-vacuity
  and topological non-triviality witnesses for Examples 1 and 2.

## Source correspondence

- Section 5, Definition (`main.tex:326-340`): `MultiMetric`.
- Section 5, Example 1 (`main.tex:341-361`): `discreteMultiMetric`,
  `discreteMultiMetric_dist_witness`.
- Section 5, Example 2 (`main.tex:363-381`): `metricSpaceLiftMultiMetric`,
  `realLiftMultiMetric`, `realLiftMultiMetric_nontrivial_topology`.
- Section 5, Definition (Open Ball) (`main.tex:401-410`): `openBall`, `self_mem_openBall`,
  `self_mem_openBall_of_pos_val`, `openBall_zero`, `openBall_ofNatMult_one`.
- Section 5, Definition (Open Set) (`main.tex:412-420`): `SubMset`, `subMsetPoints`,
  `IsOpenSubMset`.
- Section 5.1, Theorem (`main.tex:422-498`): `isOpenSubMset_empty`, `isOpenSubMset_full`,
  `isOpenSubMset_iUnion`, `isOpenSubMset_inter`, `isOpenSubMset_listInter`,
  `multiMetricPointTopology`.

## Formalization notes

While multi-metric distances take values in `NonnegMultiReal` ($0 \le a$, so $0_m = R_0^0$ and
$R_0^k$ belong to the codomain), open-set balls in Definitions 6–7 (`main.tex:401-420`) use radii
with strictly positive real part `0 < r.1.val` (matching the literal $a > 0$ definition of
$m(\mathbb{R}^+)$ at `main.tex:184`). This ensures every open ball contains its center
(`self_mem_openBall_of_pos_val`) and that the induced multi-metric topology is genuinely
non-trivial (`realLiftMultiMetric_nontrivial_topology`). The boundary sharpness lemmas
`openBall_zero` ($B_d(p, R_0^0) = \emptyset$) and `openBall_ofNatMult_one`
($B_d(p, R_0^1) = \{p\}$) show why requiring `0 < r.1.val` avoids degenerate zero-radius
openness.
-/

public section

namespace Papers.arxiv_2602_03904

section MultiPointCoords

variable {X : Type*} [DecidableEq X]

/-- Base element $x \in X$ of a multi point $p = P_x^k \in M_{pt}$. -/
noncomputable def multiPointBase {M : Mset X} (p : M.multiPoints) : X :=
  (Mset.mem_multiPoints_iff.mp p.2).choose

/-- Multiplicity $k \in \mathbb{N}$ of a multi point $p = P_x^k \in M_{pt}$. -/
noncomputable def multiPointMult {M : Mset X} (p : M.multiPoints) : ℕ :=
  (Mset.mem_multiPoints_iff.mp p.2).choose_spec.choose

theorem multiPointBase_spec {M : Mset X} (p : M.multiPoints) :
    0 < multiPointMult p ∧ multiPointMult p ≤ M.count (multiPointBase p) ∧
      p.1 = multiPoint (multiPointBase p) (multiPointMult p) :=
  (Mset.mem_multiPoints_iff.mp p.2).choose_spec.choose_spec

theorem multiPoint_eq_iff {M : Mset X} (p q : M.multiPoints) :
    p = q ↔ multiPointBase p = multiPointBase q ∧ multiPointMult p = multiPointMult q := by
  rcases multiPointBase_spec p with ⟨_, _, hp_eq⟩
  rcases multiPointBase_spec q with ⟨_, _, hq_eq⟩
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hbase, hmult⟩
    apply Subtype.ext
    rw [hp_eq, hq_eq, hbase, hmult]

end MultiPointCoords

/-- Multi-metric $d : M_{pt} \times M_{pt} \to m(\mathbb{R}^+)$ on a bounded multiset
$M \in [X]^w$ drawn from a nonempty type $X$. -/
structure MultiMetric {X : Type*} [DecidableEq X] [Nonempty X] (M : Mset X) (w : ℕ)
    (hM : M.IsBounded w) where
  /-- Distance map $d : M_{pt} \times M_{pt} \to m(\mathbb{R}^+)$. -/
  dist : M.multiPoints → M.multiPoints → NonnegMultiReal
  /-- Identity of indiscernibles: $d(P_x^i, P_y^j) = R_0^0 \iff P_x^i = P_y^j$. -/
  dist_eq_zero_iff : ∀ p q, dist p q = 0 ↔ p = q
  /-- Symmetry: $d(P_x^i, P_y^j) = d(P_y^j, P_x^i)$. -/
  dist_symm : ∀ p q, dist p q = dist q p
  /-- Triangle inequality: $d(P_x^i, P_z^k) \le d(P_x^i, P_y^j) \oplus d(P_y^j, P_z^k)$. -/
  dist_triangle : ∀ p q r, dist p r ≤ dist p q + dist q r

namespace MultiMetric

section Examples

private def multDiff (i j : ℕ) : ℕ :=
  Int.natAbs ((i : ℤ) - (j : ℤ))

private theorem multDiff_self (i : ℕ) : multDiff i i = 0 := by
  simp [multDiff]

private theorem multDiff_comm (i j : ℕ) : multDiff i j = multDiff j i := by
  unfold multDiff
  rw [← Int.natAbs_neg, neg_sub]

private theorem multDiff_triangle (i j k : ℕ) : multDiff i k ≤ multDiff i j + multDiff j k := by
  unfold multDiff
  have h : (i : ℤ) - (k : ℤ) = ((i : ℤ) - (j : ℤ)) + ((j : ℤ) - (k : ℤ)) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

private noncomputable def discreteDistAux {M : Mset (Fin 3)} (p q : M.multiPoints) :
    NonnegMultiReal := by
  classical
  exact if p = q then 0
  else NonnegMultiReal.mkOfNonneg zero_le_one (multDiff (multiPointMult p) (multiPointMult q) + 1)

private theorem discreteDistAux_self {M : Mset (Fin 3)} (p : M.multiPoints) :
    discreteDistAux p p = 0 := by
  classical
  simp [discreteDistAux]

private theorem discreteDistAux_of_ne {M : Mset (Fin 3)} {p q : M.multiPoints} (hpq : p ≠ q) :
    discreteDistAux p q = NonnegMultiReal.mkOfNonneg zero_le_one
      (multDiff (multiPointMult p) (multiPointMult q) + 1) := by
  classical
  simp [discreteDistAux, hpq]

/-- Example 1 (`main.tex:341-361`): discrete-type multi-metric on $X = \{a, b, c\}$ (`Fin 3`)
with multiplicity bound $w = 5$, given by $d(p, q) = R_0^0$ if $p = q$ and
$d(P_x^i, P_y^j) = R_1^{|i-j|+1}$ otherwise. -/
noncomputable def discreteMultiMetric (M : Mset (Fin 3)) (hM : M.IsBounded 5) :
    MultiMetric M 5 hM where
  dist := discreteDistAux
  dist_eq_zero_iff p q := by
    by_cases hpq : p = q
    · subst hpq
      simp [discreteDistAux_self]
    · rw [discreteDistAux_of_ne hpq]
      refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (hpq h)⟩
      have hval := congrArg (fun u : NonnegMultiReal ↦ u.1.val) h
      simp at hval
  dist_symm p q := by
    by_cases hpq : p = q
    · subst hpq
      rfl
    · have hqp : q ≠ p := Ne.symm hpq
      rw [discreteDistAux_of_ne hpq, discreteDistAux_of_ne hqp, multDiff_comm]
  dist_triangle p q r := by
    by_cases hpr : p = r
    · subst hpr
      rw [discreteDistAux_self]
      exact (discreteDistAux p q + discreteDistAux q p).2
    · by_cases hpq : p = q
      · subst hpq
        rw [discreteDistAux_self, zero_add]
      · by_cases hqr : q = r
        · subst hqr
          rw [discreteDistAux_self, add_zero]
        · rw [discreteDistAux_of_ne hpr, discreteDistAux_of_ne hpq, discreteDistAux_of_ne hqr]
          change (⟨1, multDiff (multiPointMult p) (multiPointMult r) + 1⟩ : MultiReal) ≤
            ⟨1, multDiff (multiPointMult p) (multiPointMult q) + 1⟩ +
              ⟨1, multDiff (multiPointMult q) (multiPointMult r) + 1⟩
          rw [MultiReal.le_iff]
          left
          simp only [MultiReal.add_val]
          linarith

/-- Example 2 (`main.tex:363-381`, general metric space form): lifting any classical metric
space $(X, \rho)$ to a multi-metric $d(P_x^i, P_y^j) = R_{\rho(x,y)}^{|i-j|}$ on any bounded
multiset $M \in [X]^w$. -/
noncomputable def metricSpaceLiftMultiMetric {X : Type*} [MetricSpace X] [DecidableEq X]
    [Nonempty X] (M : Mset X) (w : ℕ) (hM : M.IsBounded w) : MultiMetric M w hM where
  dist p q :=
    NonnegMultiReal.mkOfNonneg
      (dist_nonneg (x := multiPointBase p) (y := multiPointBase q))
      (multDiff (multiPointMult p) (multiPointMult q))
  dist_eq_zero_iff p q := by
    constructor
    · intro h
      have hval : @Dist.dist X _ (multiPointBase p) (multiPointBase q) = 0 :=
        congrArg (fun u : NonnegMultiReal ↦ u.1.val) h
      have hmult : multDiff (multiPointMult p) (multiPointMult q) = 0 :=
        congrArg (fun u : NonnegMultiReal ↦ u.1.mult) h
      rw [multiPoint_eq_iff]
      refine ⟨dist_eq_zero.mp hval, ?_⟩
      unfold multDiff at hmult
      omega
    · rintro rfl
      apply Subtype.ext
      ext <;> simp [multDiff_self]
  dist_symm p q := by
    apply Subtype.ext
    ext
    · exact dist_comm (multiPointBase p) (multiPointBase q)
    · exact multDiff_comm (multiPointMult p) (multiPointMult q)
  dist_triangle p q r := by
    apply Subtype.coe_le_coe.mp
    apply MultiReal.le_of_val_le_of_mult_le
    · exact _root_.dist_triangle (multiPointBase p) (multiPointBase q) (multiPointBase r)
    · exact multDiff_triangle (multiPointMult p) (multiPointMult q) (multiPointMult r)

/-- Example 2 specialized to $(X, \rho) = (\mathbb{R}, |\cdot|)$ and multiplicity bound
$w = 7$ (`main.tex:364-380`). -/
noncomputable def realLiftMultiMetric (M : Mset ℝ) (hM : M.IsBounded 7) :
    MultiMetric M 7 hM :=
  metricSpaceLiftMultiMetric M 7 hM

end Examples

section Submultisets

variable {X : Type*} [DecidableEq X] {M : Mset X} {w : ℕ}

/-- Submultiset $U \subseteq M$ of a multiset $M$. -/
abbrev SubMset (M : Mset X) := {U : Mset X // U ≤ M}

/-- Multi-point subset $U_{pt} \subseteq M_{pt}$ induced by a submultiset $U \subseteq M$. -/
def subMsetPoints (U : SubMset M) : Set M.multiPoints :=
  {p | p.1 ∈ U.1.multiPoints}

@[simp]
theorem mem_subMsetPoints_iff {U : SubMset M} {p : M.multiPoints} :
    p ∈ subMsetPoints U ↔ p.1 ∈ U.1.multiPoints := Iff.rfl

/-- Empty submultiset $\varnothing \subseteq M$. -/
def emptySubMset (M : Mset X) : SubMset M := ⟨0, bot_le⟩

/-- Full submultiset $M \subseteq M$. -/
def fullSubMset (M : Mset X) : SubMset M := ⟨M, le_rfl⟩

/-- Arbitrary union $\bigcup_{\alpha \in \Lambda} U_\alpha$ of submultisets of $M$. -/
noncomputable def iUnionSubMset {ι : Type*} (U : ι → SubMset M) : SubMset M :=
  ⟨Mset.iUnion fun i ↦ (U i).1, Mset.iUnion_le fun i ↦ (U i).2⟩

/-- Binary intersection $U_1 \cap U_2$ of submultisets of $M$. -/
def interSubMset (U₁ U₂ : SubMset M) : SubMset M :=
  ⟨U₁.1 ⊓ U₂.1, le_trans inf_le_left U₁.2⟩

/-- Finite intersection $\bigcap_{U \in \mathcal{F}} U$ of a finite list of submultisets of $M$. -/
def listInterSubMset (L : List (SubMset M)) : SubMset M :=
  L.foldr interSubMset (fullSubMset M)

@[simp]
theorem subMsetPoints_empty : subMsetPoints (emptySubMset M) = ∅ := by
  ext p
  simp [emptySubMset]

@[simp]
theorem subMsetPoints_full : subMsetPoints (fullSubMset M) = Set.univ := by
  ext p
  simp [fullSubMset, p.2]

theorem subMsetPoints_iUnion {ι : Type*} (hM : M.IsBounded w) (U : ι → SubMset M) :
    subMsetPoints (iUnionSubMset U) = ⋃ i, subMsetPoints (U i) := by
  ext p
  have hUi : ∀ i, (U i).1.IsBounded w := fun i ↦ hM.mono (U i).2
  simp [iUnionSubMset, Mset.multiPoints_iUnion_of_isBounded hUi]

theorem subMsetPoints_inter (U₁ U₂ : SubMset M) :
    subMsetPoints (interSubMset U₁ U₂) = subMsetPoints U₁ ∩ subMsetPoints U₂ := by
  ext p
  simp [interSubMset, Mset.multiPoints_inf]

end Submultisets

section Topology

variable {X : Type*} [DecidableEq X] [Nonempty X] {M : Mset X} {w : ℕ} {hM : M.IsBounded w}

/-- Open ball $B_d(P_x^i, R_r^k) = \{P_y^j \in M_{pt} : d(P_x^i, P_y^j) < R_r^k\}$ centered at
$p \in M_{pt}$ with non-negative multi-radius $r \in m(\mathbb{R}^+)$. -/
def openBall (d : MultiMetric M w hM) (p : M.multiPoints) (r : NonnegMultiReal) :
    Set M.multiPoints :=
  {q | d.dist p q < r}

theorem mem_openBall_iff {d : MultiMetric M w hM} {p q : M.multiPoints} {r : NonnegMultiReal} :
    q ∈ openBall d p r ↔ d.dist p q < r := Iff.rfl

theorem openBall_mono_radius (d : MultiMetric M w hM) (p : M.multiPoints)
    {r₁ r₂ : NonnegMultiReal} (hr : r₁ ≤ r₂) :
    openBall d p r₁ ⊆ openBall d p r₂ :=
  fun _ hq ↦ lt_of_lt_of_le hq hr

/-- Every open ball with strictly positive multi-radius contains its center. -/
theorem self_mem_openBall (d : MultiMetric M w hM) (p : M.multiPoints)
    {r : NonnegMultiReal} (hr : 0 < r) : p ∈ openBall d p r := by
  rw [mem_openBall_iff, (d.dist_eq_zero_iff p p).mpr rfl]
  exact hr

/-- Every open ball whose radius has strictly positive real component ($a > 0$) contains its
center. -/
theorem self_mem_openBall_of_pos_val (d : MultiMetric M w hM) (p : M.multiPoints)
    {r : NonnegMultiReal} (hr : 0 < r.1.val) : p ∈ openBall d p r :=
  self_mem_openBall d p (NonnegMultiReal.pos_of_pos_val hr)

/-- Boundary sharpness at $0_m = R_0^0$: the zero-radius open ball is empty. -/
theorem openBall_zero (d : MultiMetric M w hM) (p : M.multiPoints) : openBall d p 0 = ∅ := by
  ext q
  simp only [mem_openBall_iff, Set.mem_empty_iff_false, iff_false]
  exact not_lt_of_ge (d.dist p q).2

/-- Boundary sharpness at $R_0^1$: an open ball of zero real radius and multiplicity $1$ is the
singleton $\{p\}$. -/
theorem openBall_ofNatMult_one (d : MultiMetric M w hM) (p : M.multiPoints) :
    openBall d p (NonnegMultiReal.ofNatMult 1) = {p} := by
  ext q
  simp only [mem_openBall_iff, Set.mem_singleton_iff]
  constructor
  · intro hq
    have hlt : (d.dist p q).1 < (NonnegMultiReal.ofNatMult 1).1 := hq
    rcases MultiReal.lt_iff.mp hlt with hval_lt | ⟨hval_eq, hmult_lt⟩
    · have hnonneg : 0 ≤ (d.dist p q).1.val := NonnegMultiReal.nonneg_iff.mp (d.dist p q).2
      exact False.elim (not_lt_of_ge hnonneg hval_lt)
    · have hmult_zero : (d.dist p q).1.mult = 0 := by
        simp only [NonnegMultiReal.ofNatMult_mult] at hmult_lt
        omega
      have hdist_zero : d.dist p q = 0 :=
        Subtype.ext (MultiReal.ext hval_eq hmult_zero)
      exact ((d.dist_eq_zero_iff p q).mp hdist_zero).symm
  · intro hqp
    rw [hqp, (d.dist_eq_zero_iff p p).mpr rfl, ← NonnegMultiReal.ofNatMult_zero,
      NonnegMultiReal.ofNatMult_lt_ofNatMult_iff]
    exact Nat.zero_lt_one

/-- Open submultiset predicate ($U \in \tau_d$, `main.tex:412-420`): $U \subseteq M$ is open if
every multi point $p \in U_{pt}$ admits a multi-radius $r \in m(\mathbb{R}^+)$ with strictly
positive real component `0 < r.1.val` such that $B_d(p, r) \subseteq U_{pt}$. -/
def IsOpenSubMset (d : MultiMetric M w hM) (U : SubMset M) : Prop :=
  ∀ p ∈ subMsetPoints U,
    ∃ r : NonnegMultiReal, 0 < r.1.val ∧ openBall d p r ⊆ subMsetPoints U

/-- Theorem 5.1 (T1a) (`main.tex:435`): the empty submultiset $\varnothing$ is open in $\tau_d$. -/
theorem isOpenSubMset_empty (d : MultiMetric M w hM) : IsOpenSubMset d (emptySubMset M) := by
  intro p hp
  simp at hp

/-- Theorem 5.1 (T1b) (`main.tex:437-443`): the whole multiset $M$ is open in $\tau_d$. -/
theorem isOpenSubMset_full (d : MultiMetric M w hM) : IsOpenSubMset d (fullSubMset M) := by
  intro p _
  exact ⟨NonnegMultiReal.mkOfNonneg zero_le_one 0, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Theorem 5.1 (T2) (`main.tex:447-461`): arbitrary unions of open submultisets belong to
$\tau_d$. -/
theorem isOpenSubMset_iUnion (d : MultiMetric M w hM) {ι : Type*} {U : ι → SubMset M}
    (hU : ∀ i, IsOpenSubMset d (U i)) :
    IsOpenSubMset d (iUnionSubMset U) := by
  intro p hp
  rw [subMsetPoints_iUnion hM] at hp ⊢
  rcases Set.mem_iUnion.mp hp with ⟨i₀, hpi₀⟩
  rcases hU i₀ p hpi₀ with ⟨r, hr_pos, hr⟩
  exact ⟨r, hr_pos, fun q hq ↦ Set.mem_iUnion.mpr ⟨i₀, hr hq⟩⟩

/-- Theorem 5.1 (T3, binary case) (`main.tex:465-493`): the intersection of two open
submultisets belongs to $\tau_d$. -/
theorem isOpenSubMset_inter (d : MultiMetric M w hM) {U₁ U₂ : SubMset M}
    (h₁ : IsOpenSubMset d U₁) (h₂ : IsOpenSubMset d U₂) :
    IsOpenSubMset d (interSubMset U₁ U₂) := by
  intro p hp
  rw [subMsetPoints_inter] at hp ⊢
  rcases h₁ p hp.1 with ⟨r₁, hr₁_pos, hr₁⟩
  rcases h₂ p hp.2 with ⟨r₂, hr₂_pos, hr₂⟩
  refine ⟨min r₁ r₂, ?_, fun q hq ↦ ?_⟩
  · rcases le_total r₁ r₂ with h | h
    · simpa [min_eq_left h] using hr₁_pos
    · simpa [min_eq_right h] using hr₂_pos
  · exact ⟨hr₁ (openBall_mono_radius d p (min_le_left _ _) hq),
      hr₂ (openBall_mono_radius d p (min_le_right _ _) hq)⟩

/-- Theorem 5.1 (T3, general finite intersection) (`main.tex:465-493`): any finite intersection
$\bigcap_{m=1}^n U_m$ of open submultisets belongs to $\tau_d$. -/
theorem isOpenSubMset_listInter (d : MultiMetric M w hM) {L : List (SubMset M)}
    (hL : ∀ U ∈ L, IsOpenSubMset d U) :
    IsOpenSubMset d (listInterSubMset L) := by
  induction L with
  | nil => exact isOpenSubMset_full d
  | cons U tail ih =>
    simp only [listInterSubMset, List.foldr_cons]
    exact isOpenSubMset_inter d (hL U List.mem_cons_self)
      (ih fun V hV ↦ hL V (List.mem_cons_of_mem U hV))

/-- Open-ball topology induced by a multi-metric $d$ on the multi-point space $M_{pt}$
(`main.tex:401-498`). -/
@[instance_reducible]
def multiMetricPointTopology (d : MultiMetric M w hM) : TopologicalSpace M.multiPoints where
  IsOpen S := ∀ p ∈ S, ∃ r : NonnegMultiReal, 0 < r.1.val ∧ openBall d p r ⊆ S
  isOpen_univ _ _ :=
    ⟨NonnegMultiReal.mkOfNonneg zero_le_one 0, zero_lt_one, fun _ _ ↦ Set.mem_univ _⟩
  isOpen_inter S T hS hT p hp := by
    rcases hS p hp.1 with ⟨r₁, hr₁_pos, hr₁⟩
    rcases hT p hp.2 with ⟨r₂, hr₂_pos, hr₂⟩
    refine ⟨min r₁ r₂, ?_, fun q hq ↦ ?_⟩
    · rcases le_total r₁ r₂ with h | h
      · simpa [min_eq_left h] using hr₁_pos
      · simpa [min_eq_right h] using hr₂_pos
    · exact ⟨hr₁ (openBall_mono_radius d p (min_le_left _ _) hq),
        hr₂ (openBall_mono_radius d p (min_le_right _ _) hq)⟩
  isOpen_sUnion ℱ hℱ p hp := by
    rcases Set.mem_sUnion.mp hp with ⟨S, hSℱ, hpS⟩
    rcases hℱ S hSℱ p hpS with ⟨r, hr_pos, hr⟩
    exact ⟨r, hr_pos, fun q hq ↦ Set.mem_sUnion.mpr ⟨S, hSℱ, hr hq⟩⟩

theorem isOpenSubMset_iff_isOpen_pointTopology (d : MultiMetric M w hM) (U : SubMset M) :
    IsOpenSubMset d U ↔ (multiMetricPointTopology d).IsOpen (subMsetPoints U) :=
  Iff.rfl

end Topology

section NonVacuity

/-- Non-vacuity witness for Example 1 (`discreteMultiMetric`): on $M = \{0^1, 1^2\} \in
[\mathrm{Fin}\,3]^5$, the multi points $p = P_0^1$ and $q = P_1^2$ are distinct and satisfy
$d(P_0^1, P_1^2) = R_1^{|1-2|+1} = R_1^2$. -/
theorem discreteMultiMetric_dist_witness :
    let M : Mset (Fin 3) := ⟨![1, 2, 0]⟩
    let hM : M.IsBounded 5 :=
      (show Mset.compl 5 ⟨![4, 3, 5]⟩ = M from by
        ext x
        fin_cases x <;> simp [M]) ▸ Mset.compl_isBounded 5 ⟨![4, 3, 5]⟩
    let p : M.multiPoints :=
      ⟨multiPoint 0 1, Mset.multiPoint_mem_multiPoints Nat.one_pos (by decide)⟩
    let q : M.multiPoints :=
      ⟨multiPoint 1 2, Mset.multiPoint_mem_multiPoints (by decide) (by decide)⟩
    p ≠ q ∧ (discreteMultiMetric M hM).dist p q = NonnegMultiReal.mkOfNonneg zero_le_one 2 := by
  intro M hM p q
  have hpq : p ≠ q := by
    intro h
    have hcount : p.1.count 0 = q.1.count 0 := congrArg (fun u : M.multiPoints ↦ u.1.count 0) h
    simp [p, q] at hcount
  refine ⟨hpq, ?_⟩
  change discreteDistAux p q = NonnegMultiReal.mkOfNonneg zero_le_one 2
  rw [discreteDistAux_of_ne hpq]
  have hp_spec := multiPointBase_spec p
  have hq_spec := multiPointBase_spec q
  have hp_mult : multiPointMult p = 1 :=
    ((multiPoint_inj hp_spec.1).mp (hp_spec.2.2.symm)).2
  have hq_mult : multiPointMult q = 2 :=
    ((multiPoint_inj hq_spec.1).mp (hq_spec.2.2.symm)).2
  rw [hp_mult, hq_mult]
  rfl

/-- Non-triviality witness for Example 2 (`realLiftMultiMetric`): on the constant-multiplicity-1
multiset $M$ over $\mathbb{R}$, the induced topology $\tau_d$ contains a non-empty proper open
submultiset (the open interval $(0, 1)$) as well as a non-open submultiset (the singleton
$\{0^1\}$). -/
theorem realLiftMultiMetric_nontrivial_topology :
    let M : Mset ℝ := ⟨fun _ ↦ 1⟩
    let hM : M.IsBounded 7 :=
      (show Mset.compl 7 ⟨fun _ ↦ 6⟩ = M from by
        ext x
        simp [M]) ▸ Mset.compl_isBounded 7 ⟨fun _ ↦ 6⟩
    let d := realLiftMultiMetric M hM
    ∃ U_open U_nonopen : SubMset M,
      IsOpenSubMset d U_open ∧ U_open ≠ emptySubMset M ∧ U_open ≠ fullSubMset M ∧
      ¬ IsOpenSubMset d U_nonopen := by
  intro M hM d
  let U_open : SubMset M :=
    ⟨⟨fun x ↦ by classical exact if 0 < x ∧ x < 1 then 1 else 0⟩, fun x ↦ by
      classical
      dsimp only
      split_ifs <;> simp [M]⟩
  let U_nonopen : SubMset M :=
    ⟨⟨fun x ↦ by classical exact if x = 0 then 1 else 0⟩, fun x ↦ by
      classical
      dsimp only
      split_ifs <;> simp [M]⟩
  refine ⟨U_open, U_nonopen, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_subMsetPoints_iff.mp hp with hmem
    rcases Mset.mem_multiPoints_iff.mp hmem with ⟨x₀, k₀, hk₀, hk₀_le, hp_eq⟩
    have hp_spec := multiPointBase_spec p
    have hbase_eq : multiPointBase p = x₀ :=
      ((multiPoint_inj hp_spec.1).mp (hp_spec.2.2.symm.trans hp_eq)).1
    have hcount_pos : 0 < U_open.1.count x₀ := lt_of_lt_of_le hk₀ hk₀_le
    have hx_bounds : 0 < multiPointBase p ∧ multiPointBase p < 1 := by
      rw [hbase_eq]
      by_contra hnot
      have hzero : U_open.1.count x₀ = 0 := by
        classical
        change (if 0 < x₀ ∧ x₀ < 1 then 1 else 0) = 0
        simp [hnot]
      omega
    set x := multiPointBase p
    set δ := min x (1 - x)
    have hδ : 0 < δ := lt_min hx_bounds.1 (sub_pos.mpr hx_bounds.2)
    refine ⟨NonnegMultiReal.mkOfNonneg (le_of_lt hδ) 0, hδ, fun q hq ↦ ?_⟩
    have hq_lt : d.dist p q < NonnegMultiReal.mkOfNonneg (le_of_lt hδ) 0 := hq
    have hdist_lt : Dist.dist x (multiPointBase q) < δ := by
      rcases MultiReal.lt_iff.mp hq_lt with hval | ⟨_, hmult⟩
      · exact hval
      · exfalso
        simp only [NonnegMultiReal.mkOfNonneg_mult] at hmult
        exact Nat.not_lt_zero _ hmult
    have hy_bounds : 0 < multiPointBase q ∧ multiPointBase q < 1 := by
      rw [Real.dist_eq] at hdist_lt
      have h1 : |x - multiPointBase q| < x := lt_of_lt_of_le hdist_lt (min_le_left _ _)
      have h2 : |x - multiPointBase q| < 1 - x := lt_of_lt_of_le hdist_lt (min_le_right _ _)
      rw [abs_lt] at h1 h2
      constructor <;> linarith
    have hq_spec := multiPointBase_spec q
    have hq_mult_le : multiPointMult q ≤ 1 := by
      have hle := hq_spec.2.1
      simpa [M] using hle
    have hq_mult_one : multiPointMult q = 1 := by
      have hpos := hq_spec.1
      omega
    rw [mem_subMsetPoints_iff, hq_spec.2.2, hq_mult_one]
    apply Mset.multiPoint_mem_multiPoints Nat.one_pos
    classical
    change 1 ≤ if 0 < multiPointBase q ∧ multiPointBase q < 1 then 1 else 0
    simp [hy_bounds]
  · intro heq
    have hcount := congrArg (fun U : SubMset M ↦ U.1.count (1 / 2 : ℝ)) heq
    classical
    change (if 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 then 1 else 0) = 0 at hcount
    norm_num at hcount
  · intro heq
    have hcount := congrArg (fun U : SubMset M ↦ U.1.count (0 : ℝ)) heq
    classical
    change (if 0 < (0 : ℝ) ∧ (0 : ℝ) < 1 then 1 else 0) = 1 at hcount
    norm_num at hcount
  · intro hopen
    let p : M.multiPoints :=
      ⟨multiPoint 0 1, Mset.multiPoint_mem_multiPoints Nat.one_pos (by simp [M])⟩
    have hp : p ∈ subMsetPoints U_nonopen := by
      rw [mem_subMsetPoints_iff]
      apply Mset.multiPoint_mem_multiPoints Nat.one_pos
      classical
      change 1 ≤ if (0 : ℝ) = 0 then 1 else 0
      simp
    rcases hopen p hp with ⟨r, hr_pos, hball⟩
    let q : M.multiPoints :=
      ⟨multiPoint (r.1.val / 2) 1, Mset.multiPoint_mem_multiPoints Nat.one_pos (by simp [M])⟩
    have hp_spec := multiPointBase_spec p
    have hq_spec := multiPointBase_spec q
    have hp_base : multiPointBase p = 0 :=
      ((multiPoint_inj hp_spec.1).mp hp_spec.2.2.symm).1
    have hq_base : multiPointBase q = r.1.val / 2 :=
      ((multiPoint_inj hq_spec.1).mp hq_spec.2.2.symm).1
    have hq_ball : q ∈ openBall d p r := by
      rw [mem_openBall_iff]
      apply MultiReal.lt_iff.mpr
      left
      change Dist.dist (multiPointBase p) (multiPointBase q) < r.1.val
      rw [hp_base, hq_base, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hr_pos)]
      linarith
    have hq_mem : q ∈ subMsetPoints U_nonopen := hball hq_ball
    rcases Mset.mem_multiPoints_iff.mp (mem_subMsetPoints_iff.mp hq_mem) with
      ⟨y, k, hk, hk_le, hq_eq⟩
    have hy : r.1.val / 2 = y := ((multiPoint_inj Nat.one_pos).mp hq_eq).1
    have hcount_pos : 0 < U_nonopen.1.count (r.1.val / 2) := by
      rw [hy]
      exact lt_of_lt_of_le hk hk_le
    classical
    change 0 < if r.1.val / 2 = 0 then 1 else 0 at hcount_pos
    split_ifs at hcount_pos with hzero
    · linarith
    · omega

end NonVacuity

end MultiMetric

end Papers.arxiv_2602_03904
