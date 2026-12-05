module
/- Source paper attribution (adapted work):
   Authors: Li-Hong Xie.
   Title: "Answer some Tkachenko's questions in factorizable semitopological groups",
   arXiv:2610.15385 (v1), https://arxiv.org/abs/2610.15385.
   Copyright (c) 2026 Li-Hong Xie. Source paper licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source paper.
   No endorsement by the original author or licensor is implied. -/

public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.InductiveDimension.Classes
public import Papers.arxiv_2610_15385.Reflections
public import Papers.arxiv_2610_15385.UniversalExtension

import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sequences

/-!
# The Cone Group and Non-First-Countable Regular and Tychonoff Reflections

This module formalizes the countable, second-countable, Hausdorff, semiregular quasitopological
abelian group $G = (\mathbb{Q}^2, \tau)$ generated at $(0, 0)$ by the cone neighborhoods
$U_n = \{(0, 0)\} \cup \{(s, t) \in \mathbb{Q}^2 : |t| < |s| < 1/n\}$, together with its
weak real reflection $Y = \mathrm{WeakReal}(G) = \mathrm{Reg}(G) = \mathrm{Tych}(G)$
(`arXiv:2610.15385v1`).

## Main declarations

- `Papers.arxiv_2610_15385.ConeGroup`, `Papers.arxiv_2610_15385.ConeGroup.coneBase`,
  `Papers.arxiv_2610_15385.ConeGroup.instTopologicalSpace`,
  `Papers.arxiv_2610_15385.ConeGroup.instSeparatelyContinuousAdd`,
  `Papers.arxiv_2610_15385.ConeGroup.instContinuousNeg`,
  `Papers.arxiv_2610_15385.ConeGroup.separatesPoints_continuous`:
  the cone quasitopological abelian group $G = (\mathbb{Q}^2, \tau)$ and point separation by
  continuous real-valued functions.
- `Papers.arxiv_2610_15385.ConeGroup.coneSet`,
  `Papers.arxiv_2610_15385.ConeGroup.outsideConeSet`,
  `Papers.arxiv_2610_15385.ConeGroup.mem_closure_coneBase_diag`,
  `Papers.arxiv_2610_15385.ConeGroup.mem_closure_coneBase_antiDiag`:
  the closed double cone $K = \{(s, t) : |t| \le |s|\}$, its open complement $A = E \setminus K$,
  and diagonal/anti-diagonal boundary points in $\overline{U_n}^\tau$.
- `Papers.arxiv_2610_15385.ConeGroup.isRegularOpen_coneBase`,
  `Papers.arxiv_2610_15385.ConeGroup.instIsSemiregularSpace`,
  `Papers.arxiv_2610_15385.ConeGroup.not_t3Space`:
  countability, second countability, Hausdorffness, semiregularity, and failure of $T_3$
  regularity for $G$.
- `Papers.arxiv_2610_15385.ConeGroup.zero_mem_closure_weakReal_outsideConeSet`,
  `Papers.arxiv_2610_15385.ConeGroup.exists_continuous_bump_of_outsideConeSet`,
  `Papers.arxiv_2610_15385.ConeGroup.not_frechetUrysohnSpace_weakReal`,
  `Papers.arxiv_2610_15385.ConeGroup.not_firstCountableTopology_weakReal`,
  `Papers.arxiv_2610_15385.ConeGroup.not_secondCountableTopology_weakReal`:
  closure of $A$ at $0$ in $Y = \mathrm{WeakReal}(G)$, bump functions separating decaying sequences
  in $A$ from $K$, and failure of the Fréchet–Urysohn and countability properties in $Y$.
- `Papers.arxiv_2610_15385.exists_semiregular_quasitopological_non_frechet_reflections`,
  `Papers.arxiv_2610_15385.ConeGroup.tendsto_boundarySeq_weakReal`,
  `Papers.arxiv_2610_15385.ConeGroup.not_isQuotientMap_weakRealAddHom`,
  `Papers.arxiv_2610_15385.ConeGroup.not_isOpenMap_weakRealAddHom`,
  `Papers.arxiv_2610_15385.ConeGroup.not_isDOpenMap_weakRealAddHom`,
  `Papers.arxiv_2610_15385.ConeGroup.semiregular_and_not_t3Space`:
  counterexample to preservation of first and second countability under regular and Tychonoff
  reflections, boundary sequence convergence in $Y$, failure of quotient/open/$d$-openness for
  the canonical reflection maps, and separation of semiregularization from regular reflection.

## Source correspondence

In `arXiv:2610.15385v1` (`factorizable-semitopological-groups.tex`):
- Equations `(\ref{eq:cones})`–`(\ref{eq:cones2})`: `ConeGroup`, `ConeGroup.coneBase`,
  `ConeGroup.instTopologicalSpace`, `ConeGroup.instSeparatelyContinuousAdd`,
  `ConeGroup.instContinuousNeg`, `ConeGroup.continuous_toProd`,
  `ConeGroup.separatesPoints_continuous`.
- Equations `(\ref{eq:K-A})`–`(\ref{eq:boundary})`: `ConeGroup.coneSet`,
  `ConeGroup.outsideConeSet`, `ConeGroup.coneSet_isClosed`, `ConeGroup.coneBase_subset_coneSet`,
  `ConeGroup.mem_closure_coneBase_diag`, `ConeGroup.mem_closure_coneBase_antiDiag`.
- Lemma 2.2: `ConeGroup.instCountable`,
  `ConeGroup.instFirstCountableTopology`, `ConeGroup.instSecondCountableTopology`,
  `ConeGroup.instT2Space`, `ConeGroup.isRegularOpen_coneBase`,
  `ConeGroup.instIsSemiregularSpace`, `ConeGroup.not_regularSpace`, `ConeGroup.not_t3Space`.
- Lemma 2.3:
  `ConeGroup.zero_mem_closure_weakReal_outsideConeSet`.
- Lemma 2.4:
  `ConeGroup.exists_continuous_bump_of_outsideConeSet`.
- Proposition 2.5:
  `ConeGroup.not_frechetUrysohnSpace_weakReal`,
  `ConeGroup.not_firstCountableTopology_weakReal`,
  `ConeGroup.not_secondCountableTopology_weakReal`.
- Theorem 2.6:
  `exists_semiregular_quasitopological_non_frechet_reflections`,
  `ConeGroup.reflection_properties`.
- Remark 2.7:
  `ConeGroup.boundarySeq`, `ConeGroup.boundarySeq_notMem_coneBase_one`,
  `ConeGroup.not_tendsto_boundarySeq`, `ConeGroup.tendsto_boundarySeq_weakReal`.
- Corollary 2.9:
  `ConeGroup.not_isQuotientMap_weakRealAddHom`,
  `ConeGroup.not_isOpenMap_weakRealAddHom`,
  `ConeGroup.not_isDOpenMap_weakRealAddHom`,
  `ConeGroup.not_isQuotientMap_of_isAddRegularReflection`,
  `ConeGroup.not_isOpenMap_of_isAddRegularReflection`,
  `ConeGroup.not_isDOpenMap_of_isAddRegularReflection`.
- Remark 2.10:
  `ConeGroup.semiregular_and_not_t3Space`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_15385

open Filter Set Topology

section ConeGroupCarrier

/-- The countable additive group $E = \mathbb{Q}^2$ underlying the cone quasitopological group
$G = (E, \tau)$. -/
structure ConeGroup where
  /-- Underlying rational coordinate pair $(s, t) \in \mathbb{Q}^2$. -/
  toProd : ℚ × ℚ

namespace ConeGroup

/-- Wrap a pair $(s, t) \in \mathbb{Q}^2$ as an element of `ConeGroup`. -/
@[expose] def ofProd (p : ℚ × ℚ) : ConeGroup := ⟨p⟩

@[simp, grind =] lemma toProd_ofProd (p : ℚ × ℚ) : (ofProd p).toProd = p := rfl
@[simp, grind =] lemma ofProd_toProd (x : ConeGroup) : ofProd x.toProd = x := rfl

theorem toProd_injective : Function.Injective toProd :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ofProd h

theorem ofProd_surjective : Function.Surjective ofProd :=
  fun x ↦ ⟨x.toProd, rfl⟩

@[ext]
theorem ext {x y : ConeGroup} (h1 : x.toProd.1 = y.toProd.1) (h2 : x.toProd.2 = y.toProd.2) :
    x = y :=
  toProd_injective (Prod.ext h1 h2)

instance instAdd : Add ConeGroup where
  add x y := ⟨x.toProd + y.toProd⟩

instance instZero : Zero ConeGroup where
  zero := ⟨0⟩

instance instNeg : Neg ConeGroup where
  neg x := ⟨-x.toProd⟩

instance instSub : Sub ConeGroup where
  sub x y := ⟨x.toProd - y.toProd⟩

instance instNSMul : SMul ℕ ConeGroup where
  smul n x := ⟨n • x.toProd⟩

instance instZSMul : SMul ℤ ConeGroup where
  smul n x := ⟨n • x.toProd⟩

instance instAddCommGroup : AddCommGroup ConeGroup :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instCountable : Countable ConeGroup :=
  toProd_injective.countable

instance instDecidableEq : DecidableEq ConeGroup :=
  toProd_injective.decidableEq

@[simp, grind =] lemma toProd_zero : (0 : ConeGroup).toProd = 0 := rfl
@[simp, grind =] lemma toProd_add (x y : ConeGroup) : (x + y).toProd = x.toProd + y.toProd := rfl
@[simp, grind =] lemma toProd_neg (x : ConeGroup) : (-x).toProd = -x.toProd := rfl
@[simp, grind =] lemma toProd_sub (x y : ConeGroup) : (x - y).toProd = x.toProd - y.toProd := rfl

/-- Canonical embedding of `ConeGroup` into the Euclidean plane `WithLp 2 (ℝ × ℝ)`. -/
@[expose] noncomputable def toEuclid (x : ConeGroup) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 ((x.toProd.1 : ℝ), (x.toProd.2 : ℝ))

lemma toEuclid_def (x : ConeGroup) :
    toEuclid x = WithLp.toLp 2 ((x.toProd.1 : ℝ), (x.toProd.2 : ℝ)) := rfl

@[simp, grind =] lemma toEuclid_fst (x : ConeGroup) : (toEuclid x).fst = (x.toProd.1 : ℝ) := rfl
@[simp, grind =] lemma toEuclid_snd (x : ConeGroup) : (toEuclid x).snd = (x.toProd.2 : ℝ) := rfl

@[simp, grind =] lemma toEuclid_zero : toEuclid 0 = 0 := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

@[simp, grind =] lemma toEuclid_add (x y : ConeGroup) :
    toEuclid (x + y) = toEuclid x + toEuclid y := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

@[simp, grind =] lemma toEuclid_neg (x : ConeGroup) : toEuclid (-x) = -toEuclid x := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

@[simp, grind =] lemma toEuclid_sub (x y : ConeGroup) :
    toEuclid (x - y) = toEuclid x - toEuclid y := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

theorem toEuclid_injective : Function.Injective toEuclid := by
  intro x y h
  have h1 : (x.toProd.1 : ℝ) = (y.toProd.1 : ℝ) := congrArg WithLp.fst h
  have h2 : (x.toProd.2 : ℝ) = (y.toProd.2 : ℝ) := congrArg WithLp.snd h
  exact ext (Rat.cast_injective h1) (Rat.cast_injective h2)

/-- Euclidean norm $\|x\| = \sqrt{x_1^2 + x_2^2}$ on `ConeGroup`. -/
@[expose] noncomputable def euclidNorm (x : ConeGroup) : ℝ := ‖toEuclid x‖

lemma euclidNorm_def (x : ConeGroup) : euclidNorm x = ‖toEuclid x‖ := rfl

theorem euclidNorm_eq_sqrt (x : ConeGroup) :
    euclidNorm x = Real.sqrt ((x.toProd.1 : ℝ) ^ 2 + (x.toProd.2 : ℝ) ^ 2) := by
  rw [euclidNorm_def, WithLp.prod_norm_eq_of_L2]
  simp only [toEuclid_fst, toEuclid_snd, Real.norm_eq_abs, sq_abs]

@[simp, grind =] theorem euclidNorm_zero : euclidNorm 0 = 0 := by
  simp [euclidNorm_def]

@[simp, grind =] theorem euclidNorm_neg (x : ConeGroup) : euclidNorm (-x) = euclidNorm x := by
  simp [euclidNorm_def]

theorem euclidNorm_nonneg (x : ConeGroup) : 0 ≤ euclidNorm x :=
  norm_nonneg _

theorem euclidNorm_pos_iff {x : ConeGroup} : 0 < euclidNorm x ↔ x ≠ 0 := by
  rw [euclidNorm_def, norm_pos_iff, ← toEuclid_zero]
  exact toEuclid_injective.ne_iff

theorem euclidNorm_add_le (x y : ConeGroup) : euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  simpa [euclidNorm_def] using norm_add_le (toEuclid x) (toEuclid y)

theorem euclidNorm_le_add_sub (x y : ConeGroup) :
    euclidNorm x ≤ euclidNorm (x - y) + euclidNorm y := by
  simpa [euclidNorm_def, sub_add_cancel] using norm_add_le (toEuclid (x - y)) (toEuclid y)

/-- Basic cone neighborhood $U_n = \{0\} \cup \{(s, t) \in \mathbb{Q}^2 : |t| < |s| < 1/n\}$
indexed by $n \in \mathbb{N}^+$. -/
@[expose] def coneBase (n : ℕ+) : Set ConeGroup :=
  {0} ∪ {x : ConeGroup | |x.toProd.2| < |x.toProd.1| ∧ |x.toProd.1| < 1 / (n : ℚ)}

lemma coneBase_def (n : ℕ+) :
    coneBase n =
      {0} ∪ {x : ConeGroup | |x.toProd.2| < |x.toProd.1| ∧ |x.toProd.1| < 1 / (n : ℚ)} := rfl

@[simp, grind =]
lemma mem_coneBase_iff {n : ℕ+} {x : ConeGroup} :
    x ∈ coneBase n ↔
      x = 0 ∨ (|x.toProd.2| < |x.toProd.1| ∧ |x.toProd.1| < 1 / (n : ℚ)) := Iff.rfl

lemma zero_mem_coneBase (n : ℕ+) : (0 : ConeGroup) ∈ coneBase n :=
  Or.inl rfl

lemma neg_mem_coneBase {n : ℕ+} {x : ConeGroup} (hx : x ∈ coneBase n) : -x ∈ coneBase n := by
  rcases hx with rfl | ⟨h1, h2⟩
  · exact zero_mem_coneBase n
  · right
    simpa [abs_neg] using And.intro h1 h2

lemma coneBase_anti {m n : ℕ+} (hmn : m ≤ n) : coneBase n ⊆ coneBase m := by
  intro x hx
  rcases hx with rfl | ⟨h1, h2⟩
  · exact zero_mem_coneBase m
  · right
    have hinv : (1 : ℚ) / (n : ℚ) ≤ 1 / (m : ℚ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr m.pos) (Nat.cast_le.mpr hmn)
    exact ⟨h1, h2.trans_le hinv⟩

lemma ofProd_fst_mem_coneBase {n : ℕ+} {s : ℚ} (hs0 : s ≠ 0) (hs : |s| < 1 / (n : ℚ)) :
    ofProd (s, 0) ∈ coneBase n :=
  Or.inr ⟨by simpa using abs_pos.mpr hs0, by simpa [one_div] using hs⟩

private lemma exists_coneBase_add_subset {n : ℕ+} {u : ConeGroup} (hu : u ∈ coneBase n) :
    ∃ m : ℕ+, ∀ v ∈ coneBase m, u + v ∈ coneBase n := by
  rcases hu with rfl | ⟨h1, h2⟩
  · exact ⟨n, fun v hv ↦ by simpa using hv⟩
  · set s := u.toProd.1
    set t := u.toProd.2
    have hε : 0 < min ((|s| - |t|) / 2) ((1 / (n : ℚ) - |s|) / 2) :=
      lt_min (by linarith) (by linarith)
    rcases exists_nat_gt (1 / min ((|s| - |t|) / 2) ((1 / (n : ℚ) - |s|) / 2)) with ⟨k, hk⟩
    let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr m.pos
    have hm_lt : 1 / (m : ℚ) < min ((|s| - |t|) / 2) ((1 / (n : ℚ) - |s|) / 2) := by
      rw [div_lt_iff₀ hm_pos]
      have hk' : 1 < (k : ℚ) * min ((|s| - |t|) / 2) ((1 / (n : ℚ) - |s|) / 2) :=
        (div_lt_iff₀ hε).mp hk
      have hkm : (k : ℚ) < (m : ℚ) := by exact_mod_cast Nat.lt_succ_self k
      nlinarith
    refine ⟨m, fun v hv ↦ ?_⟩
    rcases hv with rfl | ⟨hv1, hv2⟩
    · simpa [s, t] using Or.inr ⟨h1, by simpa [one_div] using h2⟩
    · right
      have hs'_lt1 : |v.toProd.1| < (|s| - |t|) / 2 :=
        hv2.trans (hm_lt.trans_le (min_le_left _ _))
      have hs'_lt2 : |v.toProd.1| < (1 / (n : ℚ) - |s|) / 2 :=
        hv2.trans (hm_lt.trans_le (min_le_right _ _))
      have ht'_lt : |v.toProd.2| < (|s| - |t|) / 2 := hv1.trans hs'_lt1
      have htri_t : |t + v.toProd.2| ≤ |t| + |v.toProd.2| := abs_add_le t v.toProd.2
      have htri_s1 : |s| ≤ |s + v.toProd.1| + |v.toProd.1| := by
        simpa [add_sub_cancel_right] using abs_add_le (s + v.toProd.1) (-v.toProd.1)
      have htri_s2 : |s + v.toProd.1| ≤ |s| + |v.toProd.1| := abs_add_le s v.toProd.1
      refine ⟨?_, ?_⟩
      · change |t + v.toProd.2| < |s + v.toProd.1|
        linarith
      · change |s + v.toProd.1| < 1 / (n : ℚ)
        linarith

/-- The cone topology $\tau$ on $E = \mathbb{Q}^2$ whose open sets are subsets $U$ containing
$a + U_n$ for some $n \in \mathbb{N}^+$ around every $a \in U$. -/
instance instTopologicalSpace : TopologicalSpace ConeGroup where
  IsOpen U := ∀ a ∈ U, ∃ n : ℕ+, (fun x ↦ a + x) '' coneBase n ⊆ U
  isOpen_univ a _ := ⟨1, Set.subset_univ _⟩
  isOpen_inter U V hU hV a ha := by
    rcases hU a ha.1 with ⟨n₁, hn₁⟩
    rcases hV a ha.2 with ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hn₁ ⟨u, coneBase_anti (le_max_left _ _) hu, rfl⟩,
      hn₂ ⟨u, coneBase_anti (le_max_right _ _) hu, rfl⟩⟩
  isOpen_sUnion 𝒮 h𝒮 a ha := by
    rcases ha with ⟨U, hU𝒮, haU⟩
    rcases h𝒮 U hU𝒮 a haU with ⟨n, hn⟩
    exact ⟨n, hn.trans (Set.subset_sUnion_of_mem hU𝒮)⟩

theorem isOpen_iff {U : Set ConeGroup} :
    IsOpen U ↔ ∀ a ∈ U, ∃ n : ℕ+, (fun x ↦ a + x) '' coneBase n ⊆ U := Iff.rfl

theorem isOpen_vadd_coneBase (a : ConeGroup) (n : ℕ+) :
    IsOpen ((fun x ↦ a + x) '' coneBase n) := by
  rw [isOpen_iff]
  rintro _ ⟨u, hu, rfl⟩
  rcases exists_coneBase_add_subset hu with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨u + v, hm v hv, (add_assoc a u v).symm⟩

theorem isOpen_coneBase (n : ℕ+) : IsOpen (coneBase n) := by
  simpa using isOpen_vadd_coneBase 0 n

theorem coneBase_mem_nhds (n : ℕ+) : coneBase n ∈ 𝓝 (0 : ConeGroup) :=
  (isOpen_coneBase n).mem_nhds (zero_mem_coneBase n)

theorem hasBasis_nhds (a : ConeGroup) :
    (𝓝 a).HasBasis (fun _ : ℕ+ ↦ True) (fun n : ℕ+ ↦ (fun x ↦ a + x) '' coneBase n) := by
  rw [Filter.hasBasis_iff]
  intro O
  refine ⟨fun hO ↦ ?_, fun ⟨n, _, hnO⟩ ↦ ?_⟩
  · rcases mem_nhds_iff.mp hO with ⟨U, hUO, hUo, haU⟩
    rcases (isOpen_iff.mp hUo) a haU with ⟨n, hnU⟩
    exact ⟨n, trivial, hnU.trans hUO⟩
  · refine mem_of_superset ((isOpen_vadd_coneBase a n).mem_nhds ?_) hnO
    exact ⟨0, zero_mem_coneBase n, add_zero a⟩

instance instSeparatelyContinuousAdd : SeparatelyContinuousAdd ConeGroup where
  continuous_const_add {c} := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    intro a ha
    rcases (isOpen_iff.mp hU) (c + a) ha with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hn ⟨u, hu, by simp [add_assoc]⟩
  continuous_add_const {c} := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    intro a ha
    rcases (isOpen_iff.mp hU) (a + c) ha with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hn ⟨u, hu, by dsimp only; exact (add_right_comm a u c).symm⟩

instance instContinuousNeg : ContinuousNeg ConeGroup where
  continuous_neg := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    intro a ha
    rcases (isOpen_iff.mp hU) (-a) ha with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hn ⟨-u, neg_mem_coneBase hu, by dsimp only; rw [neg_add_rev, add_comm]⟩

/-- Every Euclidean-open subset of $\mathbb{Q}^2$ is $\tau$-open ($\rho \subseteq \tau$). -/
theorem continuous_toProd : Continuous (toProd : ConeGroup → ℚ × ℚ) := by
  rw [continuous_iff_continuousAt]
  intro a
  change Filter.Tendsto toProd (𝓝 a) (𝓝 a.toProd)
  rw [(hasBasis_nhds a).tendsto_iff
    ((Metric.nhds_basis_ball (x := a.toProd.1)).prod_nhds
      (Metric.nhds_basis_ball (x := a.toProd.2)))]
  rintro ⟨ε₁, ε₂⟩ ⟨hε₁, hε₂⟩
  rcases exists_rat_btwn (lt_min hε₁ hε₂) with ⟨ε, hε0, hε_lt⟩
  rcases exists_nat_gt (1 / ε) with ⟨k, hk⟩
  let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n.pos
  have hn_lt : 1 / (n : ℚ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hk' : (1 : ℚ) < (k : ℚ) * ε := (div_lt_iff₀ (Rat.cast_pos.mp hε0)).mp hk
    have hkn : (k : ℚ) < (n : ℚ) := by exact_mod_cast Nat.lt_succ_self k
    nlinarith
  have hn_lt_real : ((1 / (n : ℚ) : ℚ) : ℝ) < min ε₁ ε₂ :=
    (show ((1 / (n : ℚ) : ℚ) : ℝ) < (ε : ℝ) by exact_mod_cast hn_lt).trans hε_lt
  refine ⟨n, trivial, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : |u.toProd.1| < 1 / (n : ℚ) := by
    rcases hu with rfl | ⟨_, h2⟩
    · simp
    · exact h2
  have hu2 : |u.toProd.2| < 1 / (n : ℚ) := by
    rcases hu with rfl | ⟨h1, h2⟩
    · simp
    · exact h1.trans h2
  have hu1_real : (|u.toProd.1| : ℝ) < ((1 / (n : ℚ) : ℚ) : ℝ) := by exact_mod_cast hu1
  have hu2_real : (|u.toProd.2| : ℝ) < ((1 / (n : ℚ) : ℚ) : ℝ) := by exact_mod_cast hu2
  refine ⟨?_, ?_⟩
  · change dist (a.toProd.1 + u.toProd.1) a.toProd.1 < ε₁
    rw [Rat.dist_eq, Rat.cast_add, add_sub_cancel_left]
    exact hu1_real.trans (hn_lt_real.trans_le (min_le_left _ _))
  · change dist (a.toProd.2 + u.toProd.2) a.toProd.2 < ε₂
    rw [Rat.dist_eq, Rat.cast_add, add_sub_cancel_left]
    exact hu2_real.trans (hn_lt_real.trans_le (min_le_right _ _))

instance instT2Space : T2Space ConeGroup :=
  T2Space.of_injective_continuous toProd_injective continuous_toProd

private lemma continuous_ratCast_real : Continuous (Rat.cast : ℚ → ℝ) := by
  rw [Metric.continuous_iff]
  intro q ε hε
  rcases exists_rat_btwn hε with ⟨δ, hδ0, hδε⟩
  refine ⟨δ, by exact_mod_cast hδ0, fun p hp ↦ ?_⟩
  rw [Real.dist_eq, ← Rat.cast_sub, ← Rat.cast_abs]
  rw [Rat.dist_eq] at hp
  have hp' : ((|p - q| : ℚ) : ℝ) < (δ : ℝ) := by exact_mod_cast hp
  exact hp'.trans hδε

/-- First real coordinate projection on `ConeGroup`. -/
@[expose] def coordFst (x : ConeGroup) : ℝ := (x.toProd.1 : ℝ)

/-- Second real coordinate projection on `ConeGroup`. -/
@[expose] def coordSnd (x : ConeGroup) : ℝ := (x.toProd.2 : ℝ)

@[simp, grind =] lemma coordFst_apply (x : ConeGroup) : coordFst x = (x.toProd.1 : ℝ) := rfl
@[simp, grind =] lemma coordSnd_apply (x : ConeGroup) : coordSnd x = (x.toProd.2 : ℝ) := rfl

theorem continuous_coordFst : Continuous coordFst :=
  continuous_ratCast_real.comp (continuous_fst.comp continuous_toProd)

theorem continuous_coordSnd : Continuous coordSnd :=
  continuous_ratCast_real.comp (continuous_snd.comp continuous_toProd)

theorem continuous_toEuclid : Continuous toEuclid :=
  (WithLp.prod_lipschitzWith_toLp 2 ℝ ℝ).continuous.comp
    (continuous_coordFst.prodMk continuous_coordSnd)

/-- Continuous real-valued functions separate points of `ConeGroup`. -/
theorem separatesPoints_continuous :
    Set.SeparatesPoints {f : ConeGroup → ℝ | Continuous f} := by
  intro x y hxy
  by_cases h1 : x.toProd.1 = y.toProd.1
  · have h2 : x.toProd.2 ≠ y.toProd.2 := fun h2 ↦ hxy (ext h1 h2)
    exact ⟨coordSnd, continuous_coordSnd, Rat.cast_injective.ne h2⟩
  · exact ⟨coordFst, continuous_coordFst, Rat.cast_injective.ne h1⟩

end ConeGroup

end ConeGroupCarrier

section ConeBoundaryAndSemiregular

namespace ConeGroup

/-- The closed double cone $K = \{(s, t) \in \mathbb{Q}^2 : |t| \le |s|\}$. -/
@[expose] def coneSet : Set ConeGroup :=
  {x : ConeGroup | |x.toProd.2| ≤ |x.toProd.1|}

lemma coneSet_def : coneSet = {x : ConeGroup | |x.toProd.2| ≤ |x.toProd.1|} := rfl

@[simp, grind =]
lemma mem_coneSet_iff {x : ConeGroup} : x ∈ coneSet ↔ |x.toProd.2| ≤ |x.toProd.1| := Iff.rfl

/-- The open complement $A = E \setminus K = \{(s, t) \in \mathbb{Q}^2 : |s| < |t|\}$. -/
@[expose] def outsideConeSet : Set ConeGroup := coneSetᶜ

lemma outsideConeSet_def : outsideConeSet = coneSetᶜ := rfl

@[simp, grind =]
lemma mem_outsideConeSet_iff {x : ConeGroup} :
    x ∈ outsideConeSet ↔ |x.toProd.1| < |x.toProd.2| := by
  change ¬(|x.toProd.2| ≤ |x.toProd.1|) ↔ |x.toProd.1| < |x.toProd.2|
  exact not_le

lemma zero_mem_coneSet : (0 : ConeGroup) ∈ coneSet := by simp

lemma ne_zero_of_mem_outsideConeSet {x : ConeGroup} (hx : x ∈ outsideConeSet) : x ≠ 0 := by
  rintro rfl
  simp [outsideConeSet_def] at hx

theorem coneSet_isClosed : IsClosed coneSet :=
  (isClosed_le (continuous_abs.comp continuous_snd) (continuous_abs.comp continuous_fst)).preimage
    continuous_toProd

theorem outsideConeSet_isOpen : IsOpen outsideConeSet :=
  coneSet_isClosed.isOpen_compl

theorem coneBase_subset_coneSet (n : ℕ+) : coneBase n ⊆ coneSet := by
  intro x hx
  rcases hx with rfl | ⟨h1, _⟩
  · exact zero_mem_coneSet
  · exact h1.le

/-- **Boundary observation (`eq:boundary`, diagonal)**: For every $r \in \mathbb{Q}$ with
$|r| < 1/n$, the diagonal point $(r, r)$ lies in $\overline{U_n}^\tau$. -/
theorem mem_closure_coneBase_diag (n : ℕ+) {r : ℚ} (hr : |r| < 1 / (n : ℚ)) :
    ofProd (r, r) ∈ closure (coneBase n) := by
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds (ofProd (r, r)))]
  rintro m -
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · set d := min (1 / (m : ℚ)) (1 / (n : ℚ) + r) / 2
    have hm_pos : (0 : ℚ) < 1 / (m : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr m.pos)
    have hnr_pos : (0 : ℚ) < 1 / (n : ℚ) + r := by
      have : |r| = -r := abs_of_neg hr_neg
      linarith
    have hd_pos : 0 < d := half_pos (lt_min hm_pos hnr_pos)
    have hd_lt_m : d < 1 / (m : ℚ) :=
      (half_lt_self (lt_min hm_pos hnr_pos)).trans_le (min_le_left _ _)
    have hd_lt_nr : d < 1 / (n : ℚ) + r :=
      (half_lt_self (lt_min hm_pos hnr_pos)).trans_le (min_le_right _ _)
    refine ⟨ofProd (r - d, r), ?_, ⟨ofProd (-d, 0),
      ofProd_fst_mem_coneBase (neg_ne_zero.mpr hd_pos.ne')
        (by simpa [abs_neg, abs_of_pos hd_pos] using hd_lt_m),
      by ext <;> simp [sub_eq_add_neg]⟩⟩
    right
    have hrd_neg : r - d < 0 := by linarith
    have habs_rd : |r - d| = -r + d := by rw [abs_of_neg hrd_neg]; ring
    have habs_r : |r| = -r := abs_of_neg hr_neg
    refine ⟨?_, ?_⟩
    · change |r| < |r - d|
      linarith
    · change |r - d| < 1 / (n : ℚ)
      linarith
  · exact ⟨0, zero_mem_coneBase n, ⟨0, zero_mem_coneBase m, by ext <;> simp⟩⟩
  · set d := min (1 / (m : ℚ)) (1 / (n : ℚ) - r) / 2
    have hm_pos : (0 : ℚ) < 1 / (m : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr m.pos)
    have hnr_pos : (0 : ℚ) < 1 / (n : ℚ) - r := by
      have : |r| = r := abs_of_pos hr_pos
      linarith
    have hd_pos : 0 < d := half_pos (lt_min hm_pos hnr_pos)
    have hd_lt_m : d < 1 / (m : ℚ) :=
      (half_lt_self (lt_min hm_pos hnr_pos)).trans_le (min_le_left _ _)
    have hd_lt_nr : d < 1 / (n : ℚ) - r :=
      (half_lt_self (lt_min hm_pos hnr_pos)).trans_le (min_le_right _ _)
    refine ⟨ofProd (r + d, r), ?_, ⟨ofProd (d, 0),
      ofProd_fst_mem_coneBase hd_pos.ne' (by simpa [abs_of_pos hd_pos] using hd_lt_m),
      by ext <;> simp⟩⟩
    right
    have hrd_pos : 0 < r + d := by linarith
    have habs_rd : |r + d| = r + d := abs_of_pos hrd_pos
    have habs_r : |r| = r := abs_of_pos hr_pos
    refine ⟨?_, ?_⟩
    · change |r| < |r + d|
      linarith
    · change |r + d| < 1 / (n : ℚ)
      linarith

private def flipSnd (x : ConeGroup) : ConeGroup :=
  ofProd (x.toProd.1, -x.toProd.2)

private lemma flipSnd_involutive : Function.Involutive flipSnd := fun x ↦ by
  ext <;> simp [flipSnd]

private lemma flipSnd_add (x y : ConeGroup) : flipSnd (x + y) = flipSnd x + flipSnd y := by
  ext <;> simp [flipSnd, add_comm]

private lemma flipSnd_mem_coneBase_iff {n : ℕ+} {x : ConeGroup} :
    flipSnd x ∈ coneBase n ↔ x ∈ coneBase n := by
  simp [flipSnd, abs_neg, ConeGroup.ext_iff]

private def flipSndHomeomorph : ConeGroup ≃ₜ ConeGroup where
  toEquiv := flipSnd_involutive.toPerm flipSnd
  continuous_toFun := continuous_def.mpr fun U hU a ha ↦ by
    rcases (isOpen_iff.mp hU) (flipSnd a) ha with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hn ⟨flipSnd u, flipSnd_mem_coneBase_iff.mpr hu, (flipSnd_add a u).symm⟩
  continuous_invFun := continuous_def.mpr fun U hU a ha ↦ by
    rcases (isOpen_iff.mp hU) (flipSnd a) ha with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hn ⟨flipSnd u, flipSnd_mem_coneBase_iff.mpr hu, (flipSnd_add a u).symm⟩

/-- **Boundary observation (`eq:boundary`, anti-diagonal)**: For every $r \in \mathbb{Q}$ with
$|r| < 1/n$, the anti-diagonal point $(r, -r)$ lies in $\overline{U_n}^\tau$. -/
theorem mem_closure_coneBase_antiDiag (n : ℕ+) {r : ℚ} (hr : |r| < 1 / (n : ℚ)) :
    ofProd (r, -r) ∈ closure (coneBase n) := by
  have hdiag : ofProd (r, r) ∈ closure (coneBase n) := mem_closure_coneBase_diag n hr
  have hmem : flipSndHomeomorph (ofProd (r, r)) ∈ flipSndHomeomorph '' closure (coneBase n) :=
    Set.mem_image_of_mem _ hdiag
  rw [flipSndHomeomorph.image_closure] at hmem
  have himg : flipSndHomeomorph '' coneBase n = coneBase n := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact flipSnd_mem_coneBase_iff.mpr hy
    · intro hx
      exact ⟨flipSnd x, flipSnd_mem_coneBase_iff.mpr hx, flipSnd_involutive x⟩
  rw [himg] at hmem
  exact hmem

instance instFirstCountableTopology : FirstCountableTopology ConeGroup where
  nhds_generated_countable a := (hasBasis_nhds a).isCountablyGenerated

theorem isTopologicalBasis_vadd_coneBase :
    TopologicalSpace.IsTopologicalBasis (α := ConeGroup)
      (Set.range fun p : ConeGroup × ℕ+ ↦ (fun x ↦ p.1 + x) '' coneBase p.2) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (α := ConeGroup) ?_ ?_
  · rintro _ ⟨⟨a, n⟩, rfl⟩
    exact isOpen_vadd_coneBase a n
  · intro a W haW hWo
    rcases (isOpen_iff.mp hWo) a haW with ⟨n, hnW⟩
    exact ⟨(fun x ↦ a + x) '' coneBase n, ⟨⟨a, n⟩, rfl⟩,
      ⟨0, zero_mem_coneBase n, add_zero a⟩, hnW⟩

instance instSecondCountableTopology : SecondCountableTopology ConeGroup :=
  @TopologicalSpace.IsTopologicalBasis.secondCountableTopology ConeGroup _ _
    isTopologicalBasis_vadd_coneBase (Set.countable_range _)

/-- **Lemma 2.2 (Regular openness of basic cones)**: Every $U_n$ is regular open in $G$. -/
theorem isRegularOpen_coneBase (n : ℕ+) : TopologicalSpace.IsRegularOpen (coneBase n) := by
  rw [TopologicalSpace.isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨isOpen_coneBase n, ?_⟩
  let Kn : Set ConeGroup :=
    {x : ConeGroup | |x.toProd.2| ≤ |x.toProd.1| ∧ |x.toProd.1| ≤ 1 / (n : ℚ)}
  have hKn_closed : IsClosed Kn :=
    coneSet_isClosed.inter
      ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).preimage
        continuous_toProd)
  have hcl_sub : closure (coneBase n) ⊆ Kn := by
    refine hKn_closed.closure_subset_iff.mpr fun x hx ↦ ?_
    rcases hx with rfl | ⟨h1, h2⟩
    · simp [Kn]
    · exact ⟨h1.le, h2.le⟩
  intro x hx
  have hx_nhds : Kn ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) (interior_subset.trans hcl_sub)
  rcases ((hasBasis_nhds x).mem_iff.mp hx_nhds) with ⟨m, -, hm⟩
  have hxKn : x ∈ Kn := hm ⟨0, zero_mem_coneBase m, add_zero x⟩
  by_contra hx_not
  have hx0 : x ≠ 0 := fun h ↦ hx_not (h ▸ zero_mem_coneBase n)
  have hs_ne : x.toProd.1 ≠ 0 := by
    intro hs0
    have ht0 : x.toProd.2 = 0 := abs_nonpos_iff.mp (by simpa [hs0] using hxKn.1)
    exact hx0 (ext hs0 ht0)
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr m.pos
  have hnot_strict : ¬ (|x.toProd.2| < |x.toProd.1| ∧ |x.toProd.1| < 1 / (n : ℚ)) :=
    fun h ↦ hx_not (Or.inr h)
  rcases eq_or_lt_of_le hxKn.2 with hs_eq | hs_lt
  · set d := 1 / (2 * (m : ℚ))
    have hd_pos : 0 < d := by positivity
    have hd_lt_m : d < 1 / (m : ℚ) := by
      dsimp [d]
      rw [div_lt_div_iff₀ (by positivity) hm_pos]
      linarith
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · have hu_mem : x + ofProd (-d, 0) ∈ Kn :=
        hm ⟨ofProd (-d, 0),
          ofProd_fst_mem_coneBase (neg_ne_zero.mpr hd_pos.ne')
            (by simpa [abs_neg, abs_of_pos hd_pos] using hd_lt_m), rfl⟩
      have h1 : |x.toProd.1 + -d| ≤ 1 / (n : ℚ) := hu_mem.2
      have h2 : |x.toProd.1 + -d| = -x.toProd.1 + d := by
        rw [abs_of_neg (by linarith)]; ring
      have h3 : -x.toProd.1 = 1 / (n : ℚ) := by
        simpa [abs_of_neg hs_neg] using hs_eq
      linarith
    · have hu_mem : x + ofProd (d, 0) ∈ Kn :=
        hm ⟨ofProd (d, 0),
          ofProd_fst_mem_coneBase hd_pos.ne' (by simpa [abs_of_pos hd_pos] using hd_lt_m), rfl⟩
      have h1 : |x.toProd.1 + d| ≤ 1 / (n : ℚ) := hu_mem.2
      have h2 : |x.toProd.1 + d| = x.toProd.1 + d := abs_of_pos (by linarith)
      have h3 : x.toProd.1 = 1 / (n : ℚ) := by
        simpa [abs_of_pos hs_pos] using hs_eq
      linarith
  · have ht_eq : |x.toProd.2| = |x.toProd.1| := by
      rcases eq_or_lt_of_le hxKn.1 with h | h
      · exact h
      · exact False.elim (hnot_strict ⟨h, hs_lt⟩)
    set d := min (|x.toProd.1| / 2) (1 / (2 * (m : ℚ)))
    have hs_abs_pos : 0 < |x.toProd.1| := abs_pos.mpr hs_ne
    have hd_pos : 0 < d := lt_min (half_pos hs_abs_pos) (by positivity)
    have hd_le_half : d ≤ |x.toProd.1| / 2 := min_le_left _ _
    have hd_lt_m : d < 1 / (m : ℚ) := by
      refine (min_le_right _ _).trans_lt ?_
      rw [div_lt_div_iff₀ (by positivity) hm_pos]
      linarith
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · have hu_mem : x + ofProd (d, 0) ∈ Kn :=
        hm ⟨ofProd (d, 0),
          ofProd_fst_mem_coneBase hd_pos.ne' (by simpa [abs_of_pos hd_pos] using hd_lt_m), rfl⟩
      have h1 : |x.toProd.2 + 0| ≤ |x.toProd.1 + d| := hu_mem.1
      have h2 : |x.toProd.1 + d| = -x.toProd.1 - d := by
        have : x.toProd.1 + d < 0 := by
          have : |x.toProd.1| = -x.toProd.1 := abs_of_neg hs_neg
          linarith
        rw [abs_of_neg this]; ring
      have h3 : |x.toProd.2 + 0| = -x.toProd.1 := by
        simpa [abs_of_neg hs_neg] using ht_eq
      linarith
    · have hu_mem : x + ofProd (-d, 0) ∈ Kn :=
        hm ⟨ofProd (-d, 0),
          ofProd_fst_mem_coneBase (neg_ne_zero.mpr hd_pos.ne')
            (by simpa [abs_neg, abs_of_pos hd_pos] using hd_lt_m), rfl⟩
      have h1 : |x.toProd.2 + 0| ≤ |x.toProd.1 + -d| := hu_mem.1
      have h2 : |x.toProd.1 + -d| = x.toProd.1 - d := by
        have : 0 < x.toProd.1 + -d := by
          have : |x.toProd.1| = x.toProd.1 := abs_of_pos hs_pos
          linarith
        rw [abs_of_pos this]; ring
      have h3 : |x.toProd.2 + 0| = x.toProd.1 := by
        simpa [abs_of_pos hs_pos] using ht_eq
      linarith

/-- **Lemma 2.2 (Semiregularity)**: `ConeGroup` is a semiregular topological space. -/
instance instIsSemiregularSpace : TopologicalSpace.IsSemiregularSpace ConeGroup := by
  rw [TopologicalSpace.isSemiregularSpace_iff_exists_isRegularOpen]
  intro a O hO
  rcases ((hasBasis_nhds a).mem_iff.mp hO) with ⟨n, -, hnO⟩
  have hreg : TopologicalSpace.IsRegularOpen ((Homeomorph.addLeft a) '' coneBase n) :=
    (Homeomorph.addLeft a).isRegularOpen_image.mpr (isRegularOpen_coneBase n)
  exact ⟨(fun x ↦ a + x) '' coneBase n, hreg, ⟨0, zero_mem_coneBase n, add_zero a⟩, hnO⟩

/-- **Lemma 2.2 (Non-regularity)**: `ConeGroup` is not regular. -/
theorem not_regularSpace : ¬ RegularSpace ConeGroup := by
  intro hreg
  rcases exists_mem_nhds_isClosed_subset (coneBase_mem_nhds 1) with ⟨F, hF_nhds, hF_closed, hF_sub⟩
  rcases ((hasBasis_nhds (0 : ConeGroup)).mem_iff.mp hF_nhds) with ⟨n, -, hnF⟩
  have hnF' : coneBase n ⊆ F := by simpa using hnF
  have hcl_sub : closure (coneBase n) ⊆ coneBase 1 :=
    (hF_closed.closure_subset_iff.mpr hnF').trans hF_sub
  set r : ℚ := 1 / (2 * (n : ℚ))
  have hr_pos : 0 < r := by positivity
  have hr_lt : |r| < 1 / (n : ℚ) := by
    rw [abs_of_pos hr_pos]
    dsimp [r]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n.pos
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    linarith
  have hmem : ofProd (r, r) ∈ coneBase 1 := hcl_sub (mem_closure_coneBase_diag n hr_lt)
  rcases hmem with h0 | ⟨h1, _⟩
  · have : r = 0 := congrArg (fun x : ConeGroup ↦ x.toProd.1) h0
    linarith
  · exact lt_irrefl |r| h1

/-- **Lemma 2.2 (Failure of $T_3$)**: `ConeGroup` is not a $T_3$ space. -/
theorem not_t3Space : ¬ T3Space ConeGroup :=
  fun h ↦ not_regularSpace h.toRegularSpace

end ConeGroup

end ConeBoundaryAndSemiregular

section WeakRealObstruction

namespace ConeGroup

/-- **Lemma 2.3**: The identity $0$ belongs to the closure of $A = E \setminus K$ in
$Y = \mathrm{WeakReal}(G)$. -/
theorem zero_mem_closure_weakReal_outsideConeSet :
    (0 : WeakReal ConeGroup) ∈ closure (WeakReal.ofWeak '' outsideConeSet) := by
  have hregY : T3Space (WeakReal ConeGroup) :=
    (WeakReal.isAddRegularReflection_of_lindelofSpace separatesPoints_continuous).1
  rw [mem_closure_iff]
  intro O hOo h0O
  rcases exists_mem_nhds_isClosed_subset (hOo.mem_nhds h0O) with ⟨V, hV_nhds, hV_closed, hVO⟩
  have hV_pre : WeakReal.ofWeak ⁻¹' V ∈ 𝓝 (0 : ConeGroup) :=
    WeakReal.continuous_ofWeak.continuousAt.preimage_mem_nhds hV_nhds
  rcases ((hasBasis_nhds (0 : ConeGroup)).mem_iff.mp hV_pre) with ⟨n, -, hnV⟩
  have hnV' : WeakReal.ofWeak '' coneBase n ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hnV ⟨x, hx, zero_add x⟩
  have hcl_sub : WeakReal.ofWeak '' closure (coneBase n) ⊆ O :=
    (image_closure_subset_closure_image WeakReal.continuous_ofWeak).trans
      ((hV_closed.closure_subset_iff.mpr hnV').trans hVO)
  set r : ℚ := 1 / (2 * (n : ℚ))
  have hr_pos : 0 < r := by positivity
  have hr_lt : |r| < 1 / (n : ℚ) := by
    rw [abs_of_pos hr_pos]
    dsimp [r]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n.pos
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    linarith
  let z : ConeGroup := ofProd (r, r)
  have hzO : WeakReal.ofWeak z ∈ O :=
    hcl_sub ⟨z, mem_closure_coneBase_diag n hr_lt, rfl⟩
  have hO_nhds_z : WeakReal.ofWeak ⁻¹' O ∈ 𝓝 z :=
    (hOo.preimage WeakReal.continuous_ofWeak).mem_nhds hzO
  rcases ((hasBasis_nhds z).mem_iff.mp hO_nhds_z) with ⟨m, -, hmO⟩
  set d := min r (1 / (m : ℚ)) / 2
  have hm_pos : (0 : ℚ) < 1 / (m : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr m.pos)
  have hd_pos : 0 < d := half_pos (lt_min hr_pos hm_pos)
  have hd_lt_r : d < r := (half_lt_self (lt_min hr_pos hm_pos)).trans_le (min_le_left _ _)
  have hd_lt_m : d < 1 / (m : ℚ) :=
    (half_lt_self (lt_min hr_pos hm_pos)).trans_le (min_le_right _ _)
  let a : ConeGroup := ofProd (r - d, r)
  have ha_O : WeakReal.ofWeak a ∈ O := by
    apply hmO
    refine ⟨ofProd (-d, 0),
      ofProd_fst_mem_coneBase (neg_ne_zero.mpr hd_pos.ne')
        (by simpa [abs_neg, abs_of_pos hd_pos] using hd_lt_m), ?_⟩
    ext <;> simp [z, a, sub_eq_add_neg]
  have ha_A : a ∈ outsideConeSet := by
    rw [mem_outsideConeSet_iff]
    change |r - d| < |r|
    rw [abs_of_pos (by linarith), abs_of_pos hr_pos]
    linarith
  exact ⟨WeakReal.ofWeak a, ha_O, ⟨a, ha_A, rfl⟩⟩

/-- **Lemma 2.4**: Given a sequence $(a_j)_{j \in \mathbb{N}}$ in $A = E \setminus K$ with
$0 < \|a_{j+1}\| < \frac{1}{4}\|a_j\|$, there exists a continuous function $f : G \to [0, 1]$
vanishing identically on $K$ and satisfying $f(a_j) = 1$ for every $j \in \mathbb{N}$. -/
theorem exists_continuous_bump_of_outsideConeSet
    {a : ℕ → ConeGroup} (ha_mem : ∀ j : ℕ, a j ∈ outsideConeSet)
    (ha_norm : ∀ j : ℕ,
      0 < euclidNorm (a (j + 1)) ∧ euclidNorm (a (j + 1)) < euclidNorm (a j) / 4) :
    ∃ f : C(ConeGroup, Set.Icc (0 : ℝ) 1),
      (∀ x ∈ coneSet, (f x : ℝ) = 0) ∧ (∀ j : ℕ, (f (a j) : ℝ) = 1) := by
  have ha_pos : ∀ j : ℕ, 0 < euclidNorm (a j) := fun j ↦ by
    rcases j with _ | j
    · linarith [(ha_norm 0).1, (ha_norm 0).2]
    · exact (ha_norm j).1
  have ha_geom : ∀ j d : ℕ, euclidNorm (a (j + d)) ≤ euclidNorm (a j) * (1 / 4 : ℝ) ^ d := by
    intro j d
    induction d with
    | zero => simp
    | succ d ih =>
      calc euclidNorm (a (j + (d + 1)))
          ≤ euclidNorm (a (j + d)) / 4 := (ha_norm (j + d)).2.le
        _ ≤ (euclidNorm (a j) * (1 / 4 : ℝ) ^ d) / 4 :=
            div_le_div_of_nonneg_right ih (by norm_num)
        _ = euclidNorm (a j) * (1 / 4 : ℝ) ^ (d + 1) := by ring
  have ha_lt_of_lt : ∀ {j k : ℕ}, j < k → euclidNorm (a k) < euclidNorm (a j) / 4 := by
    intro j k hjk
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = j + 1 + d := ⟨k - j - 1, by omega⟩
    have hp : (1 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc euclidNorm (a (j + 1 + d))
        ≤ euclidNorm (a (j + 1)) * (1 / 4 : ℝ) ^ d := ha_geom (j + 1) d
      _ ≤ euclidNorm (a (j + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hp (ha_pos (j + 1)).le
      _ < euclidNorm (a j) / 4 := by simpa using (ha_norm j).2
  have ha_tendsto : Filter.Tendsto (fun j : ℕ ↦ euclidNorm (a j)) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun j : ℕ ↦ euclidNorm (a 0) * (1 / 4 : ℝ) ^ j) ?_
      (fun j ↦ (ha_pos j).le) (fun j ↦ by simpa using ha_geom 0 j)
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
  let δ : ℕ → ℝ := fun j ↦ ((|(a j).toProd.2| - |(a j).toProd.1| : ℚ) : ℝ)
  have hδ_pos : ∀ j : ℕ, 0 < δ j := fun j ↦ by
    have hlt : |(a j).toProd.1| < |(a j).toProd.2| := mem_outsideConeSet_iff.mp (ha_mem j)
    dsimp [δ]
    exact_mod_cast sub_pos.mpr hlt
  let r : ℕ → ℝ := fun j ↦ min (δ j / 2) (euclidNorm (a j) / 5)
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j ↦
    lt_min (half_pos (hδ_pos j)) (div_pos (ha_pos j) (by norm_num))
  have hr_lt_quarter : ∀ j : ℕ, r j < euclidNorm (a j) / 4 := fun j ↦
    (min_le_right _ _).trans_lt (div_lt_div_of_pos_left (ha_pos j) (by norm_num) (by norm_num))
  have hball_sub_A : ∀ (j : ℕ) (x : ConeGroup),
      euclidNorm (x - a j) < r j → x ∈ outsideConeSet := by
    intro j x hxr
    have hsq : ((x - a j).toProd.1 : ℝ) ^ 2 + ((x - a j).toProd.2 : ℝ) ^ 2 < (r j) ^ 2 := by
      rw [euclidNorm_eq_sqrt] at hxr
      exact (Real.sqrt_lt' (hr_pos j)).mp hxr
    have h1_sq : ((x - a j).toProd.1 : ℝ) ^ 2 < (δ j / 2) ^ 2 := by
      have hr_le : (r j) ^ 2 ≤ (δ j / 2) ^ 2 :=
        sq_le_sq' (by linarith [hr_pos j, hδ_pos j]) (min_le_left _ _)
      linarith [sq_nonneg ((x - a j).toProd.2 : ℝ)]
    have h2_sq : ((x - a j).toProd.2 : ℝ) ^ 2 < (δ j / 2) ^ 2 := by
      have hr_le : (r j) ^ 2 ≤ (δ j / 2) ^ 2 :=
        sq_le_sq' (by linarith [hr_pos j, hδ_pos j]) (min_le_left _ _)
      linarith [sq_nonneg ((x - a j).toProd.1 : ℝ)]
    have h1_abs : |(x.toProd.1 : ℝ) - ((a j).toProd.1 : ℝ)| < δ j / 2 := by
      have h := abs_lt.mpr (abs_lt_of_sq_lt_sq' h1_sq (half_pos (hδ_pos j)).le)
      simpa using h
    have h2_abs : |(x.toProd.2 : ℝ) - ((a j).toProd.2 : ℝ)| < δ j / 2 := by
      have h := abs_lt.mpr (abs_lt_of_sq_lt_sq' h2_sq (half_pos (hδ_pos j)).le)
      simpa using h
    have hx1 : |(x.toProd.1 : ℝ)| ≤ |((a j).toProd.1 : ℝ)| +
        |(x.toProd.1 : ℝ) - ((a j).toProd.1 : ℝ)| := by
      have h := abs_add_le ((x.toProd.1 : ℝ) - ((a j).toProd.1 : ℝ)) ((a j).toProd.1 : ℝ)
      rw [sub_add_cancel, add_comm] at h
      exact h
    have ha2 : |((a j).toProd.2 : ℝ)| ≤ |(x.toProd.2 : ℝ)| +
        |(x.toProd.2 : ℝ) - ((a j).toProd.2 : ℝ)| := by
      have : ((a j).toProd.2 : ℝ) = (x.toProd.2 : ℝ) - ((x.toProd.2 : ℝ) - ((a j).toProd.2 : ℝ)) :=
        by ring
      calc |((a j).toProd.2 : ℝ)|
          = |(x.toProd.2 : ℝ) - ((x.toProd.2 : ℝ) - ((a j).toProd.2 : ℝ))| := congrArg abs this
        _ ≤ |(x.toProd.2 : ℝ)| + |(x.toProd.2 : ℝ) - ((a j).toProd.2 : ℝ)| := abs_sub _ _
    have hδ_eq : δ j = |((a j).toProd.2 : ℝ)| - |((a j).toProd.1 : ℝ)| := by
      dsimp [δ]; push_cast; rfl
    have hlt_real : |(x.toProd.1 : ℝ)| < |(x.toProd.2 : ℝ)| := by linarith
    rw [mem_outsideConeSet_iff]
    exact_mod_cast hlt_real
  have hball_annulus : ∀ (j : ℕ) (x : ConeGroup), euclidNorm (x - a j) < r j →
      3 * euclidNorm (a j) / 4 < euclidNorm x ∧ euclidNorm x < 5 * euclidNorm (a j) / 4 := by
    intro j x hxr
    have hlt : euclidNorm (x - a j) < euclidNorm (a j) / 4 := hxr.trans (hr_lt_quarter j)
    have h1 : euclidNorm (a j) ≤ euclidNorm (x - a j) + euclidNorm x := by
      have := euclidNorm_le_add_sub (a j) x
      rwa [← euclidNorm_neg (a j - x), neg_sub] at this
    have h2 : euclidNorm x ≤ euclidNorm (x - a j) + euclidNorm (a j) :=
      euclidNorm_le_add_sub x (a j)
    exact ⟨by linarith, by linarith⟩
  have hball_disj : ∀ {j k : ℕ}, j ≠ k → ∀ x : ConeGroup,
      ¬ (euclidNorm (x - a j) < r j ∧ euclidNorm (x - a k) < r k) := by
    suffices hlt_disj : ∀ {j k : ℕ}, j < k → ∀ x : ConeGroup,
        ¬ (euclidNorm (x - a j) < r j ∧ euclidNorm (x - a k) < r k) by
      intro j k hjk x ⟨hj, hk⟩
      rcases lt_or_gt_of_ne hjk with h | h
      · exact hlt_disj h x ⟨hj, hk⟩
      · exact hlt_disj h x ⟨hk, hj⟩
    intro j k hjk x ⟨hj, hk⟩
    have hj_lo := (hball_annulus j x hj).1
    have hk_hi := (hball_annulus k x hk).2
    have hkj := ha_lt_of_lt hjk
    have hsep : 5 * euclidNorm (a k) / 4 < 3 * euclidNorm (a j) / 4 := by linarith [ha_pos j]
    linarith
  let b : ℕ → ConeGroup → ℝ := fun j x ↦ max 0 (1 - euclidNorm (x - a j) / r j)
  have hb_nonneg : ∀ j x, 0 ≤ b j x := fun _ _ ↦ le_max_left _ _
  have hb_le_one : ∀ j x, b j x ≤ 1 := fun j x ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg (euclidNorm_nonneg _) (hr_pos j).le))
  have hb_self : ∀ j, b j (a j) = 1 := fun j ↦ by
    simp [b]
  have hb_ne_zero : ∀ j x, b j x ≠ 0 → euclidNorm (x - a j) < r j := by
    intro j x hne
    have hpos : 0 < b j x := lt_of_le_of_ne (hb_nonneg j x) hne.symm
    have hsub : 0 < 1 - euclidNorm (x - a j) / r j :=
      (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
    exact (div_lt_one (hr_pos j)).mp (sub_pos.mp hsub)
  have hb_cont : ∀ j : ℕ, Continuous (b j) := fun j ↦ by
    have hnorm : Continuous (fun x : ConeGroup ↦ euclidNorm (x - a j)) := by
      simpa [euclidNorm_def, toEuclid_sub] using (continuous_toEuclid.sub continuous_const).norm
    exact continuous_const.max (continuous_const.sub (hnorm.div_const (r j)))
  let f_real : ConeGroup → ℝ := fun x ↦ ∑' j : ℕ, b j x
  have hf_coneSet : ∀ x ∈ coneSet, f_real x = 0 := by
    intro x hxK
    have hb0 : ∀ j : ℕ, b j x = 0 := fun j ↦ by
      by_contra hne
      exact (hball_sub_A j x (hb_ne_zero j x hne)) hxK
    simp [f_real, hb0]
  have hloc_fin : ∀ x₀ : ConeGroup, x₀ ≠ 0 →
      ∃ W : Set ConeGroup, IsOpen W ∧ x₀ ∈ W ∧
        ∃ N : ℕ, ∀ y ∈ W, ∀ j : ℕ, N ≤ j → b j y = 0 := by
    intro x₀ hx₀
    have hx₀_pos : 0 < euclidNorm x₀ := euclidNorm_pos_iff.mpr hx₀
    let W : Set ConeGroup := {y : ConeGroup | euclidNorm (y - x₀) < euclidNorm x₀ / 2}
    have hW_open : IsOpen W := by
      have hcont : Continuous (fun y : ConeGroup ↦ euclidNorm (y - x₀)) := by
        simpa [euclidNorm_def, toEuclid_sub] using (continuous_toEuclid.sub continuous_const).norm
      exact isOpen_lt hcont continuous_const
    have hx₀W : x₀ ∈ W := by
      change euclidNorm (x₀ - x₀) < euclidNorm x₀ / 2
      simp [half_pos hx₀_pos]
    rcases (Metric.tendsto_atTop.mp ha_tendsto) (2 * euclidNorm x₀ / 5) (by positivity) with
      ⟨N, hN⟩
    refine ⟨W, hW_open, hx₀W, N, fun y hyW j hjN ↦ ?_⟩
    by_contra hne
    have hy_ann := (hball_annulus j y (hb_ne_zero j y hne)).2
    have hx₀_le : euclidNorm x₀ ≤ euclidNorm (y - x₀) + euclidNorm y := by
      have := euclidNorm_le_add_sub x₀ y
      rwa [← euclidNorm_neg (x₀ - y), neg_sub] at this
    have hy_gt : euclidNorm x₀ / 2 < euclidNorm y := by
      have : euclidNorm (y - x₀) < euclidNorm x₀ / 2 := hyW
      linarith
    have haj_lt : euclidNorm (a j) < 2 * euclidNorm x₀ / 5 := by
      have hdist := hN j hjN
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos j)] at hdist
      exact hdist
    linarith
  have hf_mem : ∀ x : ConeGroup, f_real x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      rw [hf_coneSet 0 zero_mem_coneSet]
      exact ⟨le_rfl, zero_le_one⟩
    · rcases hloc_fin x hx0 with ⟨_, _, hxW, N, hN⟩
      have hsum_eq : f_real x = ∑ j ∈ Finset.range N, b j x :=
        tsum_eq_sum fun j hj ↦ hN x hxW j (not_lt.mp (Finset.mem_range.not.mp hj))
      rw [hsum_eq]
      refine ⟨Finset.sum_nonneg fun j _ ↦ hb_nonneg j x, ?_⟩
      by_cases hex : ∃ k ∈ Finset.range N, b k x ≠ 0
      · rcases hex with ⟨k, hkN, hk_ne⟩
        have hsingle : ∑ j ∈ Finset.range N, b j x = b k x :=
          Finset.sum_eq_single k
            (fun j _ hjk ↦ by
              by_contra hj_ne
              exact hball_disj hjk x ⟨hb_ne_zero j x hj_ne, hb_ne_zero k x hk_ne⟩)
            (fun hk_not ↦ False.elim (hk_not hkN))
        rw [hsingle]
        exact hb_le_one k x
      · push Not at hex
        rw [Finset.sum_eq_zero hex]
        exact zero_le_one
  have hfin_cont_all : ∀ m : ℕ, Continuous (fun y : ConeGroup ↦ ∑ j ∈ Finset.range m, b j y) := by
    intro m
    induction m with
    | zero => simpa using continuous_const
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hb_cont n)
  have hf_cont : Continuous f_real := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx0 : x₀ = 0
    · subst hx0
      have hcongr : f_real =ᶠ[𝓝 (0 : ConeGroup)] fun _ ↦ 0 := by
        filter_upwards [coneBase_mem_nhds 1] with y hy
        exact hf_coneSet y (coneBase_subset_coneSet 1 hy)
      exact continuousAt_const.congr hcongr.symm
    · rcases hloc_fin x₀ hx0 with ⟨W, hWo, hx₀W, N, hN⟩
      refine (hfin_cont_all N).continuousAt.congr ?_
      filter_upwards [hWo.mem_nhds hx₀W] with y hyW
      exact (tsum_eq_sum fun j hj ↦ hN y hyW j (not_lt.mp (Finset.mem_range.not.mp hj))).symm
  refine ⟨⟨fun x ↦ ⟨f_real x, hf_mem x⟩, hf_cont.subtype_mk hf_mem⟩, hf_coneSet, fun k ↦ ?_⟩
  change f_real (a k) = 1
  dsimp [f_real]
  rw [tsum_eq_single k]
  · exact hb_self k
  · intro j hjk
    by_contra hj_ne
    have hdisj := hball_disj hjk (a k) ⟨hb_ne_zero j (a k) hj_ne, ?_⟩
    · exact hdisj
    · simpa [euclidNorm_zero] using hr_pos k

/-- **Proposition 2.5 (Failure of Fréchet–Urysohn)**: $Y = \mathrm{WeakReal}(G)$ is not a
Fréchet–Urysohn space. -/
theorem not_frechetUrysohnSpace_weakReal : ¬ FrechetUrysohnSpace (WeakReal ConeGroup) := by
  intro hfu
  have hseq : (0 : WeakReal ConeGroup) ∈ seqClosure (WeakReal.ofWeak '' outsideConeSet) :=
    hfu.closure_subset_seqClosure _ zero_mem_closure_weakReal_outsideConeSet
  rcases hseq with ⟨u, hu_mem, hu_tendsto⟩
  let x : ℕ → ConeGroup := fun n ↦ (u n).toWeak
  have hx_mem : ∀ n : ℕ, x n ∈ outsideConeSet := fun n ↦ by
    rcases hu_mem n with ⟨z, hz, hzu⟩
    simpa [x, ← hzu] using hz
  have hx_pos : ∀ n : ℕ, 0 < euclidNorm (x n) := fun n ↦
    euclidNorm_pos_iff.mpr (ne_zero_of_mem_outsideConeSet (hx_mem n))
  have hx_tendsto : Filter.Tendsto (fun n : ℕ ↦ euclidNorm (x n)) Filter.atTop (𝓝 0) := by
    have h1 : Continuous (fun y : WeakReal ConeGroup ↦ coordFst y.toWeak) :=
      WeakReal.continuous_comp_toWeak continuous_coordFst
    have h2 : Continuous (fun y : WeakReal ConeGroup ↦ coordSnd y.toWeak) :=
      WeakReal.continuous_comp_toWeak continuous_coordSnd
    have heuc : Continuous (fun y : WeakReal ConeGroup ↦ toEuclid y.toWeak) :=
      (WithLp.prod_lipschitzWith_toLp 2 ℝ ℝ).continuous.comp (h1.prodMk h2)
    have ht : Filter.Tendsto (fun n : ℕ ↦ toEuclid (x n)) Filter.atTop (𝓝 0) := by
      have h0 : toEuclid (0 : WeakReal ConeGroup).toWeak = 0 := toEuclid_zero
      have hc := (heuc.tendsto 0).comp hu_tendsto
      rwa [h0] at hc
    exact tendsto_zero_iff_norm_tendsto_zero.mp ht
  have hstep : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ euclidNorm (x m) < euclidNorm (x k) / 4 := by
    intro k
    rcases (Metric.tendsto_atTop.mp hx_tendsto) (euclidNorm (x k) / 4) (by linarith [hx_pos k]) with
      ⟨N, hN⟩
    refine ⟨max N (k + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _), ?_⟩
    have hdist := hN (max N (k + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hx_pos _)] at hdist
    exact hdist
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hstep prev))
  have hφ_step :
      ∀ j : ℕ, φ j < φ (j + 1) ∧ euclidNorm (x (φ (j + 1))) < euclidNorm (x (φ j)) / 4 :=
    fun j ↦ Classical.choose_spec (hstep (φ j))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ (hφ_step j).1
  rcases exists_continuous_bump_of_outsideConeSet (a := fun j ↦ x (φ j))
    (fun j ↦ hx_mem (φ j)) (fun j ↦ ⟨hx_pos (φ (j + 1)), (hφ_step j).2⟩) with
    ⟨f, hf0, hf1⟩
  let g : WeakReal ConeGroup → ℝ := fun y ↦ (f y.toWeak : ℝ)
  have hg_cont : Continuous g :=
    WeakReal.continuous_comp_toWeak (continuous_subtype_val.comp f.continuous)
  have hg_tendsto : Filter.Tendsto (fun j : ℕ ↦ g (u (φ j))) Filter.atTop (𝓝 0) := by
    have hg0 : g 0 = 0 := hf0 0 zero_mem_coneSet
    have hc := ((hg_cont.tendsto 0).comp hu_tendsto).comp hφ_mono.tendsto_atTop
    rwa [hg0] at hc
  have hg_one : ∀ j : ℕ, g (u (φ j)) = 1 := fun j ↦ hf1 j
  simp_rw [hg_one] at hg_tendsto
  exact zero_ne_one (tendsto_nhds_unique hg_tendsto tendsto_const_nhds)

/-- **Proposition 2.5 (Failure of first countability)**: $Y = \mathrm{WeakReal}(G)$ is not
first-countable. -/
theorem not_firstCountableTopology_weakReal : ¬ FirstCountableTopology (WeakReal ConeGroup) :=
  fun _ ↦ not_frechetUrysohnSpace_weakReal inferInstance

/-- **Proposition 2.5 (Failure of second countability)**: $Y = \mathrm{WeakReal}(G)$ is not
second-countable. -/
theorem not_secondCountableTopology_weakReal : ¬ SecondCountableTopology (WeakReal ConeGroup) :=
  fun _ ↦ not_firstCountableTopology_weakReal inferInstance

end ConeGroup

end WeakRealObstruction

section MainTheoremAndCorollaries

/-- **Theorem 2.6**: There exists a countable, second-countable, Hausdorff, semiregular
quasitopological abelian group $G$ whose continuous real-valued functions separate points such
that the canonical maps to its regular reflection $Y_{\mathrm{reg}}$ and Tychonoff reflection
$Y_{\mathrm{tych}}$ are bijective, $Y_{\mathrm{reg}} \simeq_t^+ Y_{\mathrm{tych}}$ canonically,
and both reflections are countable, zero-dimensional quasitopological abelian groups that are
neither Fréchet–Urysohn nor first-countable nor second-countable. -/
theorem exists_semiregular_quasitopological_non_frechet_reflections :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G),
      Countable G ∧ SecondCountableTopology G ∧ T2Space G ∧
      TopologicalSpace.IsSemiregularSpace G ∧
      SeparatelyContinuousAdd G ∧ ContinuousNeg G ∧
      Set.SeparatesPoints {f : G → ℝ | Continuous f} ∧
      ∃ (Y_reg : Type) (_ : AddCommGroup Y_reg) (_ : TopologicalSpace Y_reg)
        (q_reg : G →+ Y_reg)
        (Y_tych : Type) (_ : AddCommGroup Y_tych) (_ : TopologicalSpace Y_tych)
        (q_tych : G →+ Y_tych),
        IsAddRegularReflection G Y_reg q_reg ∧
        IsAddTychonoffReflection G Y_tych q_tych ∧
        Function.Bijective q_reg ∧ Function.Bijective q_tych ∧
        Nonempty (Y_reg ≃ₜ+ Y_tych) ∧
        Countable Y_reg ∧ SeparatelyContinuousAdd Y_reg ∧ ContinuousNeg Y_reg ∧
        ZeroDimensionalSpace Y_reg ∧
        ¬ FrechetUrysohnSpace Y_reg ∧ ¬ FirstCountableTopology Y_reg ∧
        ¬ SecondCountableTopology Y_reg ∧
        Countable Y_tych ∧ SeparatelyContinuousAdd Y_tych ∧ ContinuousNeg Y_tych ∧
        ZeroDimensionalSpace Y_tych ∧
        ¬ FrechetUrysohnSpace Y_tych ∧ ¬ FirstCountableTopology Y_tych ∧
        ¬ SecondCountableTopology Y_tych := by
  have hreg := WeakReal.isAddRegularReflection_of_lindelofSpace ConeGroup.separatesPoints_continuous
  have htych := WeakReal.isAddTychonoffReflection ConeGroup.separatesPoints_continuous
  have _ : T35Space (WeakReal ConeGroup) := htych.1
  have hbij_q : Function.Bijective (WeakReal.weakRealAddHom ConeGroup) :=
    ⟨fun _ _ h ↦ congrArg WeakReal.toWeak h, WeakReal.ofWeak_surjective⟩
  refine ⟨ConeGroup, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ConeGroup.separatesPoints_continuous,
    WeakReal ConeGroup, inferInstance, inferInstance, WeakReal.weakRealAddHom ConeGroup,
    WeakReal ConeGroup, inferInstance, inferInstance, WeakReal.weakRealAddHom ConeGroup,
    hreg, htych, hbij_q, hbij_q,
    ⟨ContinuousAddEquiv.refl _⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    ConeGroup.not_frechetUrysohnSpace_weakReal,
    ConeGroup.not_firstCountableTopology_weakReal,
    ConeGroup.not_secondCountableTopology_weakReal,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ConeGroup.not_frechetUrysohnSpace_weakReal,
    ConeGroup.not_firstCountableTopology_weakReal,
    ConeGroup.not_secondCountableTopology_weakReal⟩

namespace ConeGroup

/-- **Theorem 2.6 (Arbitrary reflections of `ConeGroup`)**: Every regular reflection
$(Y_{\mathrm{reg}}, q_{\mathrm{reg}})$ and every Tychonoff reflection
$(Y_{\mathrm{tych}}, q_{\mathrm{tych}})$ of `ConeGroup` has bijective canonical map,
$Y_{\mathrm{reg}} \simeq_t^+ Y_{\mathrm{tych}}$, and fails to be Fréchet–Urysohn,
first-countable, or second-countable. -/
theorem reflection_properties
    {Y_reg : Type} [AddCommGroup Y_reg] [TopologicalSpace Y_reg] {q_reg : ConeGroup →+ Y_reg}
    (hreg : IsAddRegularReflection ConeGroup Y_reg q_reg)
    {Y_tych : Type} [AddCommGroup Y_tych] [TopologicalSpace Y_tych] {q_tych : ConeGroup →+ Y_tych}
    (htych : IsAddTychonoffReflection ConeGroup Y_tych q_tych) :
    Function.Bijective q_reg ∧ Function.Bijective q_tych ∧
      Nonempty (Y_reg ≃ₜ+ Y_tych) ∧
      Countable Y_reg ∧ ZeroDimensionalSpace Y_reg ∧
      ¬ FrechetUrysohnSpace Y_reg ∧ ¬ FirstCountableTopology Y_reg ∧
      ¬ SecondCountableTopology Y_reg ∧
      Countable Y_tych ∧ ZeroDimensionalSpace Y_tych ∧
      ¬ FrechetUrysohnSpace Y_tych ∧ ¬ FirstCountableTopology Y_tych ∧
      ¬ SecondCountableTopology Y_tych := by
  have hreg0 := WeakReal.isAddRegularReflection_of_lindelofSpace separatesPoints_continuous
  have htych0 := WeakReal.isAddTychonoffReflection separatesPoints_continuous
  have _ : T35Space (WeakReal ConeGroup) := htych0.1
  let e_reg : Y_reg ≃ₜ+ WeakReal ConeGroup := hreg.continuousAddEquiv hreg0
  let e_tych : Y_tych ≃ₜ+ WeakReal ConeGroup := htych.continuousAddEquiv htych0
  have _ : Countable Y_reg := Function.Injective.countable e_reg.injective
  have _ : Countable Y_tych := Function.Injective.countable e_tych.injective
  have _ : T35Space Y_reg := e_reg.toHomeomorph.isEmbedding.t35Space
  have _ : T35Space Y_tych := htych.1
  have hbij_q0 : Function.Bijective (WeakReal.weakRealAddHom ConeGroup) :=
    ⟨fun _ _ h ↦ congrArg WeakReal.toWeak h, WeakReal.ofWeak_surjective⟩
  have hq_reg : Function.Bijective q_reg := by
    have hcomp : ⇑(WeakReal.weakRealAddHom ConeGroup) = e_reg ∘ ⇑q_reg :=
      (Classical.choose_spec (hreg.2.2.2 (WeakReal ConeGroup)
        (WeakReal.weakRealAddHom ConeGroup) hreg0.2.1)).1.2
    have hbij : Function.Bijective (e_reg ∘ ⇑q_reg) := hcomp ▸ hbij_q0
    exact ⟨Function.Injective.of_comp hbij.1, hreg.2.2.1⟩
  have hq_tych : Function.Bijective q_tych := by
    have hcomp : ⇑(WeakReal.weakRealAddHom ConeGroup) = e_tych ∘ ⇑q_tych :=
      (Classical.choose_spec (htych.2.2.2 (WeakReal ConeGroup)
        (WeakReal.weakRealAddHom ConeGroup) htych0.2.1)).1.2
    have hbij : Function.Bijective (e_tych ∘ ⇑q_tych) := hcomp ▸ hbij_q0
    exact ⟨Function.Injective.of_comp hbij.1, htych.2.2.1⟩
  refine ⟨hq_reg, hq_tych, ⟨e_reg.trans e_tych.symm⟩, inferInstance, inferInstance,
    fun h ↦ not_frechetUrysohnSpace_weakReal
      (@Topology.IsInducing.frechetUrysohnSpace _ _ _ _ h e_reg.symm e_reg.symm.isInducing),
    fun _ ↦ not_firstCountableTopology_weakReal e_reg.symm.isInducing.firstCountableTopology,
    fun _ ↦ not_secondCountableTopology_weakReal e_reg.symm.isInducing.secondCountableTopology,
    inferInstance, inferInstance,
    fun h ↦ not_frechetUrysohnSpace_weakReal
      (@Topology.IsInducing.frechetUrysohnSpace _ _ _ _ h e_tych.symm e_tych.symm.isInducing),
    fun _ ↦ not_firstCountableTopology_weakReal e_tych.symm.isInducing.firstCountableTopology,
    fun _ ↦ not_secondCountableTopology_weakReal e_tych.symm.isInducing.secondCountableTopology⟩

/-- **Remark 2.7 (Boundary sequence)**: The diagonal sequence
$z_j = (\frac{1}{j+1}, \frac{1}{j+1})$ lying on the boundary of $K$. -/
@[expose] def boundarySeq (j : ℕ) : ConeGroup :=
  ofProd (1 / ((j : ℚ) + 1), 1 / ((j : ℚ) + 1))

lemma boundarySeq_def (j : ℕ) :
    boundarySeq j = ofProd (1 / ((j : ℚ) + 1), 1 / ((j : ℚ) + 1)) := rfl

@[simp, grind =] lemma boundarySeq_fst (j : ℕ) :
    (boundarySeq j).toProd.1 = 1 / ((j : ℚ) + 1) := rfl

@[simp, grind =] lemma boundarySeq_snd (j : ℕ) :
    (boundarySeq j).toProd.2 = 1 / ((j : ℚ) + 1) := rfl

/-- **Remark 2.7 (Failure of convergence in $G$)**: None of the boundary points $z_j$ enters
$U_1$, so $(z_j)$ does not converge to $0$ in $G$. -/
theorem boundarySeq_notMem_coneBase_one (j : ℕ) : boundarySeq j ∉ coneBase 1 := by
  rintro (h0 | ⟨h1, _⟩)
  · have hpos : (0 : ℚ) < 1 / ((j : ℚ) + 1) := by positivity
    have heq : (1 : ℚ) / ((j : ℚ) + 1) = 0 :=
      congrArg (fun x : ConeGroup ↦ x.toProd.1) h0
    linarith
  · exact lt_irrefl _ h1

theorem not_tendsto_boundarySeq :
    ¬ Filter.Tendsto boundarySeq Filter.atTop (𝓝 (0 : ConeGroup)) := by
  intro ht
  rcases Filter.eventually_atTop.mp (ht (coneBase_mem_nhds 1)) with ⟨N, hN⟩
  exact boundarySeq_notMem_coneBase_one N (hN N le_rfl)

/-- **Remark 2.7 (Convergence in $Y = \mathrm{WeakReal}(G)$)**: The boundary sequence $(z_j)$
converges to $0$ in $Y$. -/
theorem tendsto_boundarySeq_weakReal :
    Filter.Tendsto (fun j : ℕ ↦ WeakReal.ofWeak (boundarySeq j))
      Filter.atTop (𝓝 (0 : WeakReal ConeGroup)) := by
  have hregY : T3Space (WeakReal ConeGroup) :=
    (WeakReal.isAddRegularReflection_of_lindelofSpace separatesPoints_continuous).1
  rw [tendsto_nhds]
  intro O hOo h0O
  rcases exists_mem_nhds_isClosed_subset (hOo.mem_nhds h0O) with ⟨V, hV_nhds, hV_closed, hVO⟩
  have hV_pre : WeakReal.ofWeak ⁻¹' V ∈ 𝓝 (0 : ConeGroup) :=
    WeakReal.continuous_ofWeak.continuousAt.preimage_mem_nhds hV_nhds
  rcases ((hasBasis_nhds (0 : ConeGroup)).mem_iff.mp hV_pre) with ⟨n, -, hnV⟩
  have hnV' : WeakReal.ofWeak '' coneBase n ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hnV ⟨x, hx, zero_add x⟩
  have hcl_sub : WeakReal.ofWeak '' closure (coneBase n) ⊆ O :=
    (image_closure_subset_closure_image WeakReal.continuous_ofWeak).trans
      ((hV_closed.closure_subset_iff.mpr hnV').trans hVO)
  change ∀ᶠ j : ℕ in Filter.atTop, WeakReal.ofWeak (boundarySeq j) ∈ O
  rw [Filter.eventually_atTop]
  refine ⟨n, fun j hj ↦ hcl_sub ?_⟩
  have hr_pos : (0 : ℚ) < 1 / ((j : ℚ) + 1) := by positivity
  have hr_lt : |1 / ((j : ℚ) + 1)| < 1 / (n : ℚ) := by
    rw [abs_of_pos hr_pos]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n.pos
    have hnj : (n : ℚ) < (j : ℚ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hj
    exact one_div_lt_one_div_of_lt hn_pos hnj
  exact ⟨boundarySeq j, mem_closure_coneBase_diag n hr_lt, rfl⟩

/-- **Corollary 2.9 (Not a quotient map)**: The canonical reflection map
$q : G \to \mathrm{WeakReal}(G)$ is not a quotient map. -/
theorem not_isQuotientMap_weakRealAddHom :
    ¬ Topology.IsQuotientMap (WeakReal.weakRealAddHom ConeGroup) := by
  intro hq
  have hbij : Function.Bijective (WeakReal.weakRealAddHom ConeGroup) :=
    ⟨fun _ _ h ↦ congrArg WeakReal.toWeak h, WeakReal.ofWeak_surjective⟩
  let eqv := Equiv.ofBijective (WeakReal.weakRealAddHom ConeGroup) hbij
  let e : ConeGroup ≃ₜ WeakReal ConeGroup :=
    { toEquiv := eqv
      continuous_toFun := WeakReal.continuous_ofWeak
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        rw [← hq.isOpen_preimage]
        have hpre : WeakReal.weakRealAddHom ConeGroup ⁻¹' (eqv.symm ⁻¹' U) = U := by
          ext x
          have hcancel : eqv.symm (WeakReal.weakRealAddHom ConeGroup x) = x :=
            eqv.symm_apply_apply x
          simp only [Set.mem_preimage, hcancel]
        change IsOpen (WeakReal.weakRealAddHom ConeGroup ⁻¹' (eqv.symm ⁻¹' U))
        rwa [hpre] }
  exact not_firstCountableTopology_weakReal e.symm.isInducing.firstCountableTopology

/-- **Corollary 2.9 (Not an open map)**: The canonical reflection map
$q : G \to \mathrm{WeakReal}(G)$ is not an open map. -/
theorem not_isOpenMap_weakRealAddHom :
    ¬ IsOpenMap (WeakReal.weakRealAddHom ConeGroup) :=
  fun hopen ↦ not_isQuotientMap_weakRealAddHom
    (hopen.isQuotientMap WeakReal.continuous_ofWeak WeakReal.ofWeak_surjective)

/-- **Corollary 2.9 (Not a $d$-open map)**: The canonical reflection map
$q : G \to \mathrm{WeakReal}(G)$ is not a $d$-open map. -/
theorem not_isDOpenMap_weakRealAddHom :
    ¬ TopologicalSpace.IsDOpenMap (WeakReal.weakRealAddHom ConeGroup) := by
  intro hdopen
  have _ : T35Space (WeakReal ConeGroup) :=
    (WeakReal.isAddTychonoffReflection separatesPoints_continuous).1
  exact not_firstCountableTopology_weakReal
    (hdopen.firstCountableTopology WeakReal.continuous_ofWeak WeakReal.ofWeak_surjective)

/-- **Corollary 2.9 (Arbitrary regular reflection map)**: Neither is the canonical map
$q_{\mathrm{reg}}$ to any regular reflection of `ConeGroup` a quotient, open, or $d$-open map. -/
theorem not_isQuotientMap_of_isAddRegularReflection
    {Y_reg : Type} [AddCommGroup Y_reg] [TopologicalSpace Y_reg] {q_reg : ConeGroup →+ Y_reg}
    (hreg : IsAddRegularReflection ConeGroup Y_reg q_reg) :
    ¬ Topology.IsQuotientMap q_reg ∧ ¬ IsOpenMap q_reg ∧ ¬ TopologicalSpace.IsDOpenMap q_reg := by
  have _ : T3Space Y_reg := hreg.1
  have htych0 := WeakReal.isAddTychonoffReflection separatesPoints_continuous
  have hreg0 := WeakReal.isAddRegularReflection_of_lindelofSpace separatesPoints_continuous
  have _ : T35Space (WeakReal ConeGroup) := htych0.1
  let e : Y_reg ≃ₜ+ WeakReal ConeGroup := hreg.continuousAddEquiv hreg0
  have hnot_fc : ¬ FirstCountableTopology Y_reg :=
    fun _ ↦ not_firstCountableTopology_weakReal e.symm.isInducing.firstCountableTopology
  have hbij : Function.Bijective q_reg :=
    (reflection_properties hreg htych0).1
  have hnot_quot : ¬ Topology.IsQuotientMap q_reg := by
    intro hq
    let eqv := Equiv.ofBijective q_reg hbij
    let eh : ConeGroup ≃ₜ Y_reg :=
      { toEquiv := eqv
        continuous_toFun := hreg.2.1
        continuous_invFun := by
          rw [continuous_def]
          intro U hU
          rw [← hq.isOpen_preimage]
          have hpre : ⇑q_reg ⁻¹' (eqv.symm ⁻¹' U) = U := by
            ext x
            have hcancel : eqv.symm (q_reg x) = x := eqv.symm_apply_apply x
            simp only [Set.mem_preimage, hcancel]
          change IsOpen (⇑q_reg ⁻¹' (eqv.symm ⁻¹' U))
          rwa [hpre] }
    exact hnot_fc eh.symm.isInducing.firstCountableTopology
  exact ⟨hnot_quot,
    fun hopen ↦ hnot_quot (hopen.isQuotientMap hreg.2.1 hreg.2.2.1),
    fun hdopen ↦ hnot_fc (hdopen.firstCountableTopology hreg.2.1 hreg.2.2.1)⟩

/-- **Remark 2.10 (Separation of semiregularization and regular reflection)**: `ConeGroup` is
semiregular ($G_{\mathrm{sr}} = G$) yet not $T_3$, separating the semiregularization from the
regular reflection $T_3(G)$. -/
theorem semiregular_and_not_t3Space :
    TopologicalSpace.IsSemiregularSpace ConeGroup ∧ ¬ T3Space ConeGroup :=
  ⟨inferInstance, not_t3Space⟩

end ConeGroup

end MainTheoremAndCorollaries

end Papers.arxiv_2610_15385
