module

/- Source paper attribution (adapted work):
   Adapted from: Hibiki Kato, Tamotsu Onozaki, Yoshitaka Saiki, and Yasumasa Sugita,
   "Finite Invariant Sets with Bridging Points in Logistic IFS", arXiv:2604.13124 (v2),
   https://arxiv.org/abs/2604.13124. Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Two-Map Iterated Function Systems, Toss-and-Catch Orbits, and Logistic-Tent Primitives

This module develops the foundational definitions and structural lemmas for finite invariant sets,
bridging points, and fixed and period-$2$ points of logistic and tent maps in two-map random
iterated function systems (IFS).

## Main declarations

- `Papers.arxiv_2604_13124.IsTwoMapIFSInvariant`,
  `Papers.arxiv_2604_13124.isTwoMapIFSInvariant_iff_setHutchinsonOp`: set invariance
  $\Lambda = g(\Lambda) \cup h(\Lambda)$ for a two-map IFS and its identification with a fixed
  point of `Dynamics.setHutchinsonOp`.
- `Papers.arxiv_2604_13124.TwoMapStep`,
  `Papers.arxiv_2604_13124.IsTwoMapStronglyConnected`,
  `Papers.arxiv_2604_13124.IsTossAndCatch`,
  `Papers.arxiv_2604_13124.IsNPointTossAndCatch`: one-step transitions, positive-length
  reachability across all pairs of states, finite strongly connected invariant sets (toss-and-catch
  structures), and $n$-point toss-and-catch sets.
- `Papers.arxiv_2604_13124.bridgingPoints`, `Papers.arxiv_2604_13124.IsBridgingPoint`,
  `Papers.arxiv_2604_13124.bridgingPoints_eq_empty_or_nonempty`: points of $\Lambda$ belonging to
  neither `Function.periodicPts g` nor `Function.periodicPts h`, together with the emptiness
  dichotomy.
- `Papers.arxiv_2604_13124.hasDerivAt_logisticMap`, `Papers.arxiv_2604_13124.deriv_logisticMap`,
  `Papers.arxiv_2604_13124.hasDerivAt_tentMapFamily_of_lt_half`,
  `Papers.arxiv_2604_13124.hasDerivAt_tentMapFamily_of_half_lt`,
  `Papers.arxiv_2604_13124.abs_deriv_tentMapFamily_of_ne_half`,
  `Papers.arxiv_2604_13124.tentMapFamily_eq_of_mem_Ico_left`,
  `Papers.arxiv_2604_13124.tentMapFamily_eq_of_mem_Ico_right`: derivatives and half-open branch
  evaluations for logistic and tent maps.
- `Papers.arxiv_2604_13124.logisticFixedPt`, `Papers.arxiv_2604_13124.logisticPeriodTwoMinus`,
  `Papers.arxiv_2604_13124.logisticPeriodTwoPlus`,
  `Papers.arxiv_2604_13124.logisticMap_iterate_two_sub_self`,
  `Papers.arxiv_2604_13124.minimalPeriod_logisticMap_eq_two_iff`: nontrivial fixed point,
  period-$2$ orbit endpoints, quartic second-iterate factorization, and minimal-period-$2$
  characterization for the logistic family.

## Source correspondence

- Preprint version: `arXiv:2604.13124v2`.
- `main.tex`, Section I (`eq: IFS`, eq. (2), `eq:bridging`, and footnote `[12]` `NOTE`):
  `IsTwoMapIFSInvariant`, `TwoMapStep`, `IsTwoMapStronglyConnected`, `IsTossAndCatch`,
  `IsNPointTossAndCatch`, `bridgingPoints`, `IsBridgingPoint`,
  `bridgingPoints_eq_empty_or_nonempty`, `isNPointTossAndCatch_range_of_cycle`,
  `subset_Ioo_of_strictMono`.
- `main.tex`, Sections II and IV: `hasDerivAt_logisticMap`, `deriv_logisticMap`,
  `hasDerivAt_tentMapFamily_of_lt_half`, `deriv_tentMapFamily_of_lt_half`,
  `hasDerivAt_tentMapFamily_of_half_lt`, `deriv_tentMapFamily_of_half_lt`,
  `abs_deriv_tentMapFamily_of_ne_half`, `tentMapFamily_eq_of_mem_Ico_left`,
  `tentMapFamily_eq_of_mem_Ico_right`, `logisticFixedPt`, `logisticMap_eq_self_iff`,
  `logisticMap_eq_logisticFixedPt_iff`, `logisticPeriodTwoMinus`, `logisticPeriodTwoPlus`,
  `logisticMap_iterate_two_sub_self`, `minimalPeriod_logisticMap_eq_two_iff`,
  `add_rpow_one_third_cubed`, `lt_of_pow_three_lt`, `eq_of_depressed_cubic_eq`,
  `depressed_cubic_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2604_13124

open Dynamics Set Function
open scoped Topology

/-! ### 1. Two-map IFS invariant sets, reachability, toss-and-catch, and bridging points -/

section TwoMapIFS

variable {X : Type*}

/-- A subset $\Lambda \subseteq X$ is invariant under the two-map iterated function system
$\{g, h\}$ if $\Lambda = g(\Lambda) \cup h(\Lambda)$. -/
def IsTwoMapIFSInvariant (g h : X → X) (Λ : Set X) : Prop := Λ = g '' Λ ∪ h '' Λ

/-- Definitional equality for `IsTwoMapIFSInvariant`. -/
theorem isTwoMapIFSInvariant_def (g h : X → X) (Λ : Set X) :
    IsTwoMapIFSInvariant g h Λ = (Λ = g '' Λ ∪ h '' Λ) := rfl

@[simp, grind =]
theorem isTwoMapIFSInvariant_iff {g h : X → X} {Λ : Set X} :
    IsTwoMapIFSInvariant g h Λ ↔ Λ = g '' Λ ∪ h '' Λ := Iff.rfl

/-- Symmetry of two-map IFS invariance under swapping the branch maps $g$ and $h$. -/
theorem IsTwoMapIFSInvariant.symm_maps {g h : X → X} {Λ : Set X}
    (hΛ : IsTwoMapIFSInvariant g h Λ) : IsTwoMapIFSInvariant h g Λ := by
  rw [isTwoMapIFSInvariant_iff, union_comm]; exact hΛ

/-- If $\Lambda$ is invariant under $\{g, h\}$, then $g$ maps $\Lambda$ into $\Lambda$. -/
theorem IsTwoMapIFSInvariant.mapsTo_left {g h : X → X} {Λ : Set X}
    (hΛ : IsTwoMapIFSInvariant g h Λ) : MapsTo g Λ Λ := fun x hx ↦ by
  rw [hΛ]; exact Or.inl ⟨x, hx, rfl⟩

/-- If $\Lambda$ is invariant under $\{g, h\}$, then $h$ maps $\Lambda$ into $\Lambda$. -/
theorem IsTwoMapIFSInvariant.mapsTo_right {g h : X → X} {Λ : Set X}
    (hΛ : IsTwoMapIFSInvariant g h Λ) : MapsTo h Λ Λ := fun x hx ↦ by
  rw [hΛ]; exact Or.inr ⟨x, hx, rfl⟩

/-- Two-map IFS invariance $\Lambda = g(\Lambda) \cup h(\Lambda)$ is equivalent to $\Lambda$ being
a fixed point of the set-level Hutchinson operator `Dynamics.setHutchinsonOp` for `![g, h]`. -/
theorem isTwoMapIFSInvariant_iff_setHutchinsonOp (g h : X → X) (Λ : Set X) :
    IsTwoMapIFSInvariant g h Λ ↔ setHutchinsonOp ![g, h] Λ = Λ := by
  have hunion : setHutchinsonOp ![g, h] Λ = g '' Λ ∪ h '' Λ := by ext x; simp [Fin.exists_fin_two]
  rw [isTwoMapIFSInvariant_iff, hunion, eq_comm]

/-- One-step transition relation of a two-map IFS $\{g, h\}$: $y$ is reached from $x$ in one step
if $y = g(x)$ or $y = h(x)$. -/
def TwoMapStep (g h : X → X) (x y : X) : Prop := y = g x ∨ y = h x

/-- Definitional equality for `TwoMapStep`. -/
theorem twoMapStep_def (g h : X → X) (x y : X) :
    TwoMapStep g h x y = (y = g x ∨ y = h x) := rfl

@[simp, grind =]
theorem twoMapStep_iff {g h : X → X} {x y : X} :
    TwoMapStep g h x y ↔ y = g x ∨ y = h x := Iff.rfl

/-- Symmetry of `TwoMapStep` in the two maps $g$ and $h$. -/
theorem TwoMapStep.symm_maps {g h : X → X} {x y : X} (hs : TwoMapStep g h x y) :
    TwoMapStep h g x y := hs.symm

/-- A subset $\Lambda \subseteq X$ is strongly connected under the two-map IFS $\{g, h\}$ if every
point $y \in \Lambda$ is reachable from every initial point $x \in \Lambda$ by a positive number of
applications of $g$ and $h$. -/
def IsTwoMapStronglyConnected (g h : X → X) (Λ : Set X) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, Relation.TransGen (TwoMapStep g h) x y

/-- Definitional equality for `IsTwoMapStronglyConnected`. -/
theorem isTwoMapStronglyConnected_def (g h : X → X) (Λ : Set X) :
    IsTwoMapStronglyConnected g h Λ =
      ∀ x ∈ Λ, ∀ y ∈ Λ, Relation.TransGen (TwoMapStep g h) x y := rfl

@[simp, grind =]
theorem isTwoMapStronglyConnected_iff {g h : X → X} {Λ : Set X} :
    IsTwoMapStronglyConnected g h Λ ↔
      ∀ x ∈ Λ, ∀ y ∈ Λ, Relation.TransGen (TwoMapStep g h) x y := Iff.rfl

private lemma transGen_twoMapStep_symm_maps {g h : X → X} {x y : X}
    (ht : Relation.TransGen (TwoMapStep g h) x y) :
    Relation.TransGen (TwoMapStep h g) x y := by
  induction ht with
  | single hs => exact Relation.TransGen.single hs.symm_maps
  | tail _ hs ih => exact Relation.TransGen.tail ih hs.symm_maps

/-- Symmetry of `IsTwoMapStronglyConnected` under swapping $g$ and $h$. -/
theorem IsTwoMapStronglyConnected.symm_maps {g h : X → X} {Λ : Set X}
    (hc : IsTwoMapStronglyConnected g h Λ) : IsTwoMapStronglyConnected h g Λ :=
  fun x hx y hy ↦ transGen_twoMapStep_symm_maps (hc x hx y hy)

/-- On any subset $\Lambda$ mapped into itself by $g$, positive-step strong connectivity
`IsTwoMapStronglyConnected` is equivalent to reflexive-transitive reachability across all pairs in
$\Lambda$. -/
theorem isTwoMapStronglyConnected_iff_reflTransGen_of_mapsTo_left {g h : X → X} {Λ : Set X}
    (hg : MapsTo g Λ Λ) :
    IsTwoMapStronglyConnected g h Λ ↔
      ∀ x ∈ Λ, ∀ y ∈ Λ, Relation.ReflTransGen (TwoMapStep g h) x y :=
  ⟨fun hc x hx y hy ↦ (hc x hx y hy).to_reflTransGen,
    fun hrt x hx y hy ↦ Relation.TransGen.head' (Or.inl rfl) (hrt (g x) (hg hx) y hy)⟩

/-- On any two-map IFS invariant set $\Lambda$, positive-step strong connectivity is equivalent to
reflexive-transitive reachability between all pairs of points in $\Lambda$. -/
theorem isTwoMapStronglyConnected_iff_reflTransGen {g h : X → X} {Λ : Set X}
    (hΛ : IsTwoMapIFSInvariant g h Λ) :
    IsTwoMapStronglyConnected g h Λ ↔
      ∀ x ∈ Λ, ∀ y ∈ Λ, Relation.ReflTransGen (TwoMapStep g h) x y :=
  isTwoMapStronglyConnected_iff_reflTransGen_of_mapsTo_left hΛ.mapsTo_left

/-- A subset $\Lambda \subseteq X$ is a **toss-and-catch** structure of the two-map IFS $\{g, h\}$
if $\Lambda$ is nonempty, finite, invariant ($\Lambda = g(\Lambda) \cup h(\Lambda)$), and strongly
connected under $\{g, h\}$. -/
def IsTossAndCatch (g h : X → X) (Λ : Set X) : Prop :=
  Λ.Nonempty ∧ Λ.Finite ∧ IsTwoMapIFSInvariant g h Λ ∧ IsTwoMapStronglyConnected g h Λ

/-- Definitional equality for `IsTossAndCatch`. -/
theorem isTossAndCatch_def (g h : X → X) (Λ : Set X) :
    IsTossAndCatch g h Λ =
      (Λ.Nonempty ∧ Λ.Finite ∧ IsTwoMapIFSInvariant g h Λ ∧ IsTwoMapStronglyConnected g h Λ) := rfl

@[simp, grind =]
theorem isTossAndCatch_iff {g h : X → X} {Λ : Set X} :
    IsTossAndCatch g h Λ ↔
      Λ.Nonempty ∧ Λ.Finite ∧ IsTwoMapIFSInvariant g h Λ ∧ IsTwoMapStronglyConnected g h Λ :=
  Iff.rfl

/-- Symmetry of `IsTossAndCatch` under swapping the maps $g$ and $h$. -/
theorem IsTossAndCatch.symm_maps {g h : X → X} {Λ : Set X} (hΛ : IsTossAndCatch g h Λ) :
    IsTossAndCatch h g Λ := ⟨hΛ.1, hΛ.2.1, hΛ.2.2.1.symm_maps, hΛ.2.2.2.symm_maps⟩

/-- A subset $\Lambda \subseteq X$ is an **$n$-point toss-and-catch** structure of $\{g, h\}$ if it
is a toss-and-catch structure of cardinality $n$. -/
def IsNPointTossAndCatch (g h : X → X) (n : ℕ) (Λ : Set X) : Prop :=
  IsTossAndCatch g h Λ ∧ Λ.ncard = n

/-- Definitional equality for `IsNPointTossAndCatch`. -/
theorem isNPointTossAndCatch_def (g h : X → X) (n : ℕ) (Λ : Set X) :
    IsNPointTossAndCatch g h n Λ = (IsTossAndCatch g h Λ ∧ Λ.ncard = n) := rfl

@[simp, grind =]
theorem isNPointTossAndCatch_iff {g h : X → X} {n : ℕ} {Λ : Set X} :
    IsNPointTossAndCatch g h n Λ ↔ IsTossAndCatch g h Λ ∧ Λ.ncard = n := Iff.rfl

/-- Symmetry of `IsNPointTossAndCatch` under swapping $g$ and $h$. -/
theorem IsNPointTossAndCatch.symm_maps {g h : X → X} {n : ℕ} {Λ : Set X}
    (hΛ : IsNPointTossAndCatch g h n Λ) : IsNPointTossAndCatch h g n Λ :=
  ⟨hΛ.1.symm_maps, hΛ.2⟩

/-- Every $n$-point toss-and-catch structure has strictly positive cardinality $0 < n$. -/
theorem IsNPointTossAndCatch.pos {g h : X → X} {n : ℕ} {Λ : Set X}
    (hΛ : IsNPointTossAndCatch g h n Λ) : 0 < n := by
  rw [← hΛ.2]; exact (ncard_pos hΛ.1.2.1).mpr hΛ.1.1

/-- Characterization of `IsNPointTossAndCatch` for the coercion of a `Finset X`. -/
theorem isNPointTossAndCatch_coe_finset_iff {g h : X → X} {n : ℕ} {S : Finset X} :
    IsNPointTossAndCatch g h n (S : Set X) ↔
      S.Nonempty ∧ IsTwoMapIFSInvariant g h (S : Set X) ∧
        IsTwoMapStronglyConnected g h (S : Set X) ∧ S.card = n := by
  rw [isNPointTossAndCatch_iff, isTossAndCatch_iff, Finset.coe_nonempty, ncard_coe_finset]
  exact ⟨fun ⟨⟨hne, _, hinv, hsc⟩, hcard⟩ ↦ ⟨hne, hinv, hsc, hcard⟩,
    fun ⟨hne, hinv, hsc, hcard⟩ ↦ ⟨⟨hne, S.finite_toSet, hinv, hsc⟩, hcard⟩⟩

/-- Every fixed point of $f$ belongs to `Function.periodicPts f`. -/
theorem mem_periodicPts_of_isFixedPt {f : X → X} {x : X} (hx : IsFixedPt f x) :
    x ∈ periodicPts f :=
  mk_mem_periodicPts Nat.one_pos (hx.isPeriodicPt 1)

/-- Every point of positive minimal period under $f$ belongs to `Function.periodicPts f`. -/
theorem mem_periodicPts_of_minimalPeriod_pos {f : X → X} {x : X}
    (hpos : 0 < minimalPeriod f x) : x ∈ periodicPts f :=
  mk_mem_periodicPts hpos (isPeriodicPt_minimalPeriod f x)

/-- If $x \ne y$ and $f^[r](x) = f^[r](y)$ for a periodic point $y$ of $f$, then $x$ is not a
periodic point of $f$. -/
theorem notMem_periodicPts_of_iterate_eq {f : X → X} {x y : X}
    (hne : x ≠ y) (hy : y ∈ periodicPts f) {r : ℕ} (hiter : f^[r] x = f^[r] y) :
    x ∉ periodicPts f := by
  intro hx; rw [mem_periodicPts] at hx hy
  obtain ⟨m, hm, hxm⟩ := hx; obtain ⟨n, hn, hyn⟩ := hy
  let q : ℕ := (r + 1) * m * n
  have hrq : r ≤ q := by
    have : 1 ≤ m * n := Nat.mul_pos hm hn
    calc r ≤ (r + 1) * 1 := by omega
      _ ≤ (r + 1) * (m * n) := Nat.mul_le_mul_left (r + 1) this
      _ = q := (Nat.mul_assoc _ _ _).symm
  have hxq : f^[q] x = x := (show q = m * ((r + 1) * n) by ring) ▸ hxm.mul_const ((r + 1) * n)
  have hyq : f^[q] y = y := (show q = n * ((r + 1) * m) by ring) ▸ hyn.mul_const ((r + 1) * m)
  have heq : f^[q] x = f^[q] y := by
    rw [← Nat.sub_add_cancel hrq, Function.iterate_add_apply, hiter,
      ← Function.iterate_add_apply, Nat.sub_add_cancel hrq]
  exact hne (hxq.symm.trans (heq.trans hyq))

/-- Any injectively indexed $n$-tuple (`0 < n`) closed under $g$ and $h$, surjective under
$\{g, h\}$, and traversed by a directed Hamiltonian cycle of $\{g, h\}$-steps has range forming an
$n$-point toss-and-catch structure. -/
theorem isNPointTossAndCatch_range_of_cycle {g h : X → X} {n : ℕ}
    (hn : 0 < n) (pts : Fin n → X) (hinj : Injective pts)
    (hg_mem : ∀ i, g (pts i) ∈ range pts) (hh_mem : ∀ i, h (pts i) ∈ range pts)
    (hsurj : ∀ i, ∃ j, g (pts j) = pts i ∨ h (pts j) = pts i)
    (perm : Fin n → Fin n) (hperm : Surjective perm)
    (hstep : ∀ i : Fin n, TwoMapStep g h (pts (perm i))
      (pts (perm ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩))) :
    IsNPointTossAndCatch g h n (range pts) := by
  classical
  rw [isNPointTossAndCatch_iff, isTossAndCatch_iff]
  refine ⟨⟨⟨pts ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩⟩, finite_range pts, ?_, ?_⟩, ?_⟩
  · rw [isTwoMapIFSInvariant_iff]; ext y; simp only [mem_range, mem_union, mem_image]
    refine ⟨fun ⟨i, hy⟩ ↦ ?_, ?_⟩
    · subst hy; obtain ⟨j, hgj | hhj⟩ := hsurj i
      · exact Or.inl ⟨pts j, ⟨j, rfl⟩, hgj⟩
      · exact Or.inr ⟨pts j, ⟨j, rfl⟩, hhj⟩
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩) <;> [exact hg_mem i; exact hh_mem i]
  · let c : ℕ → X := fun k ↦ pts (perm ⟨k % n, Nat.mod_lt k hn⟩)
    have hstep_c : ∀ k, TwoMapStep g h (c k) (c (k + 1)) := fun k ↦ by
      have heq : (⟨(k + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(k % n + 1) % n, Nat.mod_lt _ hn⟩ := Fin.ext (Nat.mod_add_mod k n 1).symm
      dsimp only [c]; rw [heq]; exact hstep ⟨k % n, Nat.mod_lt k hn⟩
    have hchain : ∀ k m : ℕ, 0 < m → Relation.TransGen (TwoMapStep g h) (c k) (c (k + m)) := by
      intro k m hm; induction m with
      | zero => exact absurd hm (lt_irrefl 0)
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
        · exact Relation.TransGen.single (hstep_c k)
        · rw [← Nat.add_assoc]; exact Relation.TransGen.tail (ih hpos) (hstep_c (k + m))
    have hper_mul : ∀ b q : ℕ, c (b + q * n) = c b := fun b q ↦ by
      dsimp only [c]; congr 2; exact Fin.ext (Nat.add_mul_mod_self_right b q n)
    rw [isTwoMapStronglyConnected_iff]; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨i₀, rfl⟩ := hperm i; obtain ⟨j₀, rfl⟩ := hperm j
    have hca : c i₀.1 = pts (perm i₀) := by
      dsimp only [c]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt i₀.2)
    have hcb : c j₀.1 = pts (perm j₀) := by
      dsimp only [c]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt j₀.2)
    let q := i₀.1 + 1
    have hlt : i₀.1 < j₀.1 + q * n := by have := Nat.mul_le_mul_left q hn; omega
    have hreach := hchain i₀.1 (j₀.1 + q * n - i₀.1) (Nat.sub_pos_of_lt hlt)
    rwa [Nat.add_sub_of_le hlt.le, hper_mul, hca, hcb] at hreach
  · have hcoe : range pts = ↑(Finset.univ.image pts) := by simp
    rw [hcoe, ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Any strictly monotone tuple `pts : Fin (n + 1) → ℝ` with `0 < pts 0` and `pts (Fin.last n) < 1`
has range contained in `(0, 1)`. -/
theorem subset_Ioo_of_strictMono {n : ℕ} {pts : Fin (n + 1) → ℝ} (hmono : StrictMono pts)
    (h0 : 0 < pts 0) (hlast : pts (Fin.last n) < 1) : range pts ⊆ Ioo 0 1 := by
  rintro _ ⟨i, rfl⟩
  exact ⟨lt_of_lt_of_le h0 (hmono.monotone (Fin.zero_le i)),
    lt_of_le_of_lt (hmono.monotone (Fin.le_last i)) hlast⟩

/-- The set of **bridging points** of a subset $\Lambda \subseteq X$ under a two-map IFS $\{g, h\}$,
defined as $\Lambda \setminus (\Lambda_g \cup \Lambda_h)$ where $\Lambda_g$ and $\Lambda_h$ are the
sets of periodic points of $g$ and $h$. -/
def bridgingPoints (g h : X → X) (Λ : Set X) : Set X := Λ \ (periodicPts g ∪ periodicPts h)

/-- Definitional equality for `bridgingPoints`. -/
theorem bridgingPoints_def (g h : X → X) (Λ : Set X) :
    bridgingPoints g h Λ = Λ \ (periodicPts g ∪ periodicPts h) := rfl

@[simp, grind =]
theorem mem_bridgingPoints_iff {g h : X → X} {Λ : Set X} {x : X} :
    x ∈ bridgingPoints g h Λ ↔ x ∈ Λ ∧ x ∉ periodicPts g ∧ x ∉ periodicPts h := by
  rw [bridgingPoints_def, mem_sdiff, mem_union, not_or]

/-- A point $x \in X$ is a **bridging point** of $\Lambda$ under $\{g, h\}$ if it belongs to
`bridgingPoints g h Λ`. -/
def IsBridgingPoint (g h : X → X) (Λ : Set X) (x : X) : Prop := x ∈ bridgingPoints g h Λ

/-- Definitional equality for `IsBridgingPoint`. -/
theorem isBridgingPoint_def (g h : X → X) (Λ : Set X) (x : X) :
    IsBridgingPoint g h Λ x = (x ∈ bridgingPoints g h Λ) := rfl

@[simp, grind =]
theorem isBridgingPoint_iff {g h : X → X} {Λ : Set X} {x : X} :
    IsBridgingPoint g h Λ x ↔ x ∈ Λ ∧ x ∉ periodicPts g ∧ x ∉ periodicPts h :=
  mem_bridgingPoints_iff

/-- Symmetry of `bridgingPoints` under swapping $g$ and $h$. -/
theorem bridgingPoints_comm (g h : X → X) (Λ : Set X) :
    bridgingPoints g h Λ = bridgingPoints h g Λ := by
  rw [bridgingPoints_def, bridgingPoints_def, union_comm]

/-- Dichotomy for bridging points: either $\Lambda \setminus (\Lambda_g \cup \Lambda_h) = \emptyset$
(all points of $\Lambda$ are periodic for $g$ or $h$) or $\Lambda$ contains at least one bridging
point. -/
theorem bridgingPoints_eq_empty_or_nonempty (g h : X → X) (Λ : Set X) :
    bridgingPoints g h Λ = ∅ ∨ (bridgingPoints g h Λ).Nonempty :=
  eq_empty_or_nonempty (bridgingPoints g h Λ)

end TwoMapIFS

/-! ### 2. Derivatives and half-open `[0, 1)` formulas for logistic and tent maps -/

section DerivativesAndTentBranches

/-- Exact derivative of the logistic map $L_\gamma(x) = \gamma x (1 - x)$ at any $x \in \mathbb{R}$:
$L_\gamma'(x) = \gamma (1 - 2 x)$. -/
theorem hasDerivAt_logisticMap (γ x : ℝ) :
    HasDerivAt (logisticMap γ) (γ * (1 - 2 * x)) x := by
  rw [logisticMap_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ γ * t) (γ * 1) x := (hasDerivAt_id x).const_mul γ
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  convert h1.mul h2 using 1
  ring

/-- Pointwise evaluation of `deriv (Dynamics.logisticMap γ) x`. -/
@[simp, grind =]
theorem deriv_logisticMap (γ x : ℝ) :
    deriv (logisticMap γ) x = γ * (1 - 2 * x) :=
  (hasDerivAt_logisticMap γ x).deriv

/-- On the open left half $(-\infty, 1/2)$, the tent map $T_\mu$ has derivative $\mu$. -/
theorem hasDerivAt_tentMapFamily_of_lt_half {μ x : ℝ} (hx : x < 1 / 2) :
    HasDerivAt (tentMapFamily μ) μ x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ μ * t) μ x := by simpa using (hasDerivAt_id x).const_mul μ
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hx] with t ht
  exact tentMapFamily_of_le_half ht.le

/-- For $x < 1/2$, `deriv (Dynamics.tentMapFamily μ) x = μ`. -/
theorem deriv_tentMapFamily_of_lt_half {μ x : ℝ} (hx : x < 1 / 2) :
    deriv (tentMapFamily μ) x = μ :=
  (hasDerivAt_tentMapFamily_of_lt_half hx).deriv

/-- On the open right half $(1/2, \infty)$, the tent map $T_\mu$ has derivative $-\mu$. -/
theorem hasDerivAt_tentMapFamily_of_half_lt {μ x : ℝ} (hx : 1 / 2 < x) :
    HasDerivAt (tentMapFamily μ) (-μ) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hlin : HasDerivAt (fun t : ℝ ↦ μ * (1 - t)) (-μ) x := by
    convert hsub.const_mul μ using 1; ring
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  exact tentMapFamily_of_half_le ht.le

/-- For $1/2 < x$, `deriv (Dynamics.tentMapFamily μ) x = -μ`. -/
theorem deriv_tentMapFamily_of_half_lt {μ x : ℝ} (hx : 1 / 2 < x) :
    deriv (tentMapFamily μ) x = -μ :=
  (hasDerivAt_tentMapFamily_of_half_lt hx).deriv

/-- Away from the turning point $x = 1/2$, the absolute derivative of the tent map $T_\mu$ is
constant and equal to $|\mu|$. -/
theorem abs_deriv_tentMapFamily_of_ne_half {μ x : ℝ} (hx : x ≠ 1 / 2) :
    |deriv (tentMapFamily μ) x| = |μ| := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [deriv_tentMapFamily_of_lt_half hlt]
  · rw [deriv_tentMapFamily_of_half_lt hgt, abs_neg]

/-- Compatibility of `Dynamics.tentMapFamily` with the half-open left branch $[0, 1/2)$:
for $x \in [0, 1/2)$, $T_\mu(x) = \mu x$. -/
theorem tentMapFamily_eq_of_mem_Ico_left {μ x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 2)) :
    tentMapFamily μ x = μ * x :=
  tentMapFamily_of_le_half hx.2.le

/-- Compatibility of `Dynamics.tentMapFamily` with the half-open right branch $[1/2, 1)$:
for $x \in [1/2, 1)$, $T_\mu(x) = -\mu (x - 1)$. -/
theorem tentMapFamily_eq_of_mem_Ico_right {μ x : ℝ} (hx : x ∈ Ico (1 / 2 : ℝ) 1) :
    tentMapFamily μ x = -μ * (x - 1) := by
  rw [tentMapFamily_of_half_le hx.1]; ring

end DerivativesAndTentBranches

/-! ### 3. Logistic fixed points and period-2 points -/

section LogisticFixedAndPeriodTwo

/-- The nontrivial fixed point $x_\gamma^* = (\gamma - 1) / \gamma$ of the logistic map
$L_\gamma(x) = \gamma x (1 - x)$ for $\gamma \ne 0$. -/
noncomputable def logisticFixedPt (γ : ℝ) : ℝ := (γ - 1) / γ

/-- Definitional equality for `logisticFixedPt`. -/
theorem logisticFixedPt_def : logisticFixedPt = fun γ : ℝ ↦ (γ - 1) / γ := rfl

@[simp, grind =]
theorem logisticFixedPt_apply (γ : ℝ) : logisticFixedPt γ = (γ - 1) / γ := rfl

/-- Complement identity $1 - (\gamma - 1) / \gamma = 1 / \gamma$ for $\gamma \ne 0$. -/
theorem one_sub_logisticFixedPt {γ : ℝ} (hγ : γ ≠ 0) :
    1 - logisticFixedPt γ = 1 / γ := by
  rw [logisticFixedPt_apply]; field_simp; ring

/-- For $\gamma \ne 0$, `logisticFixedPt γ` is a fixed point of `Dynamics.logisticMap γ`. -/
theorem isFixedPt_logisticMap_logisticFixedPt {γ : ℝ} (hγ : γ ≠ 0) :
    IsFixedPt (logisticMap γ) (logisticFixedPt γ) := by
  rw [IsFixedPt, logisticMap_apply, logisticFixedPt_apply]; field_simp; ring

/-- For $\gamma \ne 0$, the fixed points of $L_\gamma(x) = \gamma x (1 - x)$ in $\mathbb{R}$ are
precisely $0$ and $(\gamma - 1) / \gamma$. -/
theorem logisticMap_eq_self_iff {γ x : ℝ} (hγ : γ ≠ 0) :
    logisticMap γ x = x ↔ x = 0 ∨ x = logisticFixedPt γ := by
  rw [logisticMap_apply, logisticFixedPt_apply]
  have hfac : γ * x * (1 - x) - x = -x * (γ * x - (γ - 1)) := by ring
  rw [← sub_eq_zero, hfac, mul_eq_zero, neg_eq_zero, sub_eq_zero, eq_div_iff hγ]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\gamma \ne 0$, the preimages of `logisticFixedPt γ` under `Dynamics.logisticMap γ` are
$1 / \gamma$ and `logisticFixedPt γ`. -/
theorem logisticMap_eq_logisticFixedPt_iff {γ x : ℝ} (hγ : γ ≠ 0) :
    logisticMap γ x = logisticFixedPt γ ↔ x = 1 / γ ∨ x = logisticFixedPt γ := by
  rw [logisticMap_apply, logisticFixedPt_apply]
  constructor
  · intro h
    have hmul : γ * (γ * x * (1 - x)) = γ - 1 :=
      (congrArg (γ * ·) h).trans (mul_div_cancel₀ (γ - 1) hγ)
    have hfac : (γ * x - 1) * (γ * x - (γ - 1)) = 0 := by linear_combination -hmul
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl ((eq_div_iff hγ).mpr (by linarith))
    · exact Or.inr ((eq_div_iff hγ).mpr (by linarith))
  · rintro (rfl | rfl)
    · field_simp
    · field_simp; ring

/-- Lower endpoint $x_-(\beta) = \frac{\beta + 1 - \sqrt{(\beta + 1)(\beta - 3)}}{2\beta}$ of the
minimal-period-2 orbit of the logistic map $L_\beta$ for $\beta > 3$. -/
noncomputable def logisticPeriodTwoMinus (β : ℝ) : ℝ :=
  (β + 1 - √((β + 1) * (β - 3))) / (2 * β)

/-- Definitional equality for `logisticPeriodTwoMinus`. -/
theorem logisticPeriodTwoMinus_def :
    logisticPeriodTwoMinus = fun β : ℝ ↦ (β + 1 - √((β + 1) * (β - 3))) / (2 * β) := rfl

@[simp, grind =]
theorem logisticPeriodTwoMinus_apply (β : ℝ) :
    logisticPeriodTwoMinus β = (β + 1 - √((β + 1) * (β - 3))) / (2 * β) := rfl

/-- Upper endpoint $x_+(\beta) = \frac{\beta + 1 + \sqrt{(\beta + 1)(\beta - 3)}}{2\beta}$ of the
minimal-period-2 orbit of the logistic map $L_\beta$ for $\beta > 3$. -/
noncomputable def logisticPeriodTwoPlus (β : ℝ) : ℝ :=
  (β + 1 + √((β + 1) * (β - 3))) / (2 * β)

/-- Definitional equality for `logisticPeriodTwoPlus`. -/
theorem logisticPeriodTwoPlus_def :
    logisticPeriodTwoPlus = fun β : ℝ ↦ (β + 1 + √((β + 1) * (β - 3))) / (2 * β) := rfl

@[simp, grind =]
theorem logisticPeriodTwoPlus_apply (β : ℝ) :
    logisticPeriodTwoPlus β = (β + 1 + √((β + 1) * (β - 3))) / (2 * β) := rfl

/-- Sum identity $x_-(\beta) + x_+(\beta) = (\beta + 1) / \beta$ for $\beta \ne 0$. -/
theorem logisticPeriodTwo_sum {β : ℝ} (hβ : β ≠ 0) :
    logisticPeriodTwoMinus β + logisticPeriodTwoPlus β = (β + 1) / β := by
  rw [logisticPeriodTwoMinus_apply, logisticPeriodTwoPlus_apply]; field_simp; ring

/-- For $\beta > 3$, `logisticPeriodTwoMinus β` satisfies the period-$2$ quadratic equation
$\beta^2 x^2 - \beta(\beta + 1)x + (\beta + 1) = 0$. -/
theorem logisticPeriodTwoMinus_quad {β : ℝ} (hβ : 3 < β) :
    β ^ 2 * (logisticPeriodTwoMinus β) ^ 2 -
      β * (β + 1) * logisticPeriodTwoMinus β + (β + 1) = 0 := by
  rw [logisticPeriodTwoMinus_apply]
  have hβ0 : β ≠ 0 := by linarith
  have hsq : √((β + 1) * (β - 3)) ^ 2 = (β + 1) * (β - 3) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  field_simp; linear_combination hsq

/-- For $\beta > 3$, any root of $\beta^2 x^2 - \beta(\beta + 1)x + (\beta + 1) = 0$ equals
`logisticPeriodTwoMinus β` or `logisticPeriodTwoPlus β`. -/
theorem eq_periodTwoMinus_or_plus_of_quad {β x : ℝ} (hβ : 3 < β)
    (hquad : β ^ 2 * x ^ 2 - β * (β + 1) * x + (β + 1) = 0) :
    x = logisticPeriodTwoMinus β ∨ x = logisticPeriodTwoPlus β := by
  set s := √((β + 1) * (β - 3))
  have hs : s ^ 2 = (β + 1) * (β - 3) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hprod : (2 * β * x - (β + 1 - s)) * (2 * β * x - (β + 1 + s)) = 0 := by
    linear_combination 4 * hquad - hs
  have h2β : 2 * β ≠ 0 := by linarith
  rcases mul_eq_zero.mp hprod with hm | hp
  · left; rw [logisticPeriodTwoMinus_apply, eq_div_iff h2β]; linarith
  · right; rw [logisticPeriodTwoPlus_apply, eq_div_iff h2β]; linarith

/-- Exact quartic polynomial factorization of $L_\beta^2(x) - x$ into its fixed-point factors and
its period-2 quadratic factor:
$$L_\beta^2(x) - x = -x (\beta x - (\beta - 1)) (\beta^2 x^2 - \beta(\beta + 1) x + (\beta + 1)).$$
-/
theorem logisticMap_iterate_two_sub_self (β x : ℝ) :
    (logisticMap β)^[2] x - x =
      -x * (β * x - (β - 1)) * (β ^ 2 * x ^ 2 - β * (β + 1) * x + (β + 1)) := by
  change logisticMap β (logisticMap β x) - x = _
  rw [logisticMap_apply, logisticMap_apply]; ring

/-- For $\beta > 3$, the two period-2 points satisfy
`logisticPeriodTwoMinus β < logisticPeriodTwoPlus β`. -/
theorem logisticPeriodTwoMinus_lt_logisticPeriodTwoPlus {β : ℝ} (hβ : 3 < β) :
    logisticPeriodTwoMinus β < logisticPeriodTwoPlus β := by
  rw [logisticPeriodTwoMinus_apply, logisticPeriodTwoPlus_apply]
  have hrad_pos : 0 < √((β + 1) * (β - 3)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

private lemma sqrt_period_two_lt {β : ℝ} (hβ : 3 < β) :
    √((β + 1) * (β - 3)) < β - 1 := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ β - 1)]
  exact Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

/-- For $\beta > 3$, `logisticPeriodTwoMinus β` lies strictly inside $(0, 1)$. -/
theorem logisticPeriodTwoMinus_mem_Ioo {β : ℝ} (hβ : 3 < β) :
    logisticPeriodTwoMinus β ∈ Ioo (0 : ℝ) 1 := by
  rw [logisticPeriodTwoMinus_apply, mem_Ioo]
  have hlt := sqrt_period_two_lt hβ
  have hrad_nn : 0 ≤ √((β + 1) * (β - 3)) := Real.sqrt_nonneg _
  have hden_pos : 0 < 2 * β := by linarith
  exact ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

/-- For $\beta > 3$, `logisticPeriodTwoPlus β` lies strictly inside $(0, 1)$. -/
theorem logisticPeriodTwoPlus_mem_Ioo {β : ℝ} (hβ : 3 < β) :
    logisticPeriodTwoPlus β ∈ Ioo (0 : ℝ) 1 := by
  rw [logisticPeriodTwoPlus_apply, mem_Ioo]
  have hlt := sqrt_period_two_lt hβ
  have hrad_nn : 0 ≤ √((β + 1) * (β - 3)) := Real.sqrt_nonneg _
  have hden_pos : 0 < 2 * β := by linarith
  exact ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

/-- For $\beta > 3$, $L_\beta$ maps `logisticPeriodTwoMinus β` to `logisticPeriodTwoPlus β`. -/
theorem logisticMap_logisticPeriodTwoMinus {β : ℝ} (hβ : 3 < β) :
    logisticMap β (logisticPeriodTwoMinus β) = logisticPeriodTwoPlus β := by
  rw [logisticMap_apply, logisticPeriodTwoMinus_apply, logisticPeriodTwoPlus_apply]
  have hβ0 : β ≠ 0 := by linarith
  have hsq : √((β + 1) * (β - 3)) ^ 2 = (β + 1) * (β - 3) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  field_simp; linear_combination -hsq

/-- For $\beta > 3$, $L_\beta$ maps `logisticPeriodTwoPlus β` to `logisticPeriodTwoMinus β`. -/
theorem logisticMap_logisticPeriodTwoPlus {β : ℝ} (hβ : 3 < β) :
    logisticMap β (logisticPeriodTwoPlus β) = logisticPeriodTwoMinus β := by
  rw [logisticMap_apply, logisticPeriodTwoPlus_apply, logisticPeriodTwoMinus_apply]
  have hβ0 : β ≠ 0 := by linarith
  have hsq : √((β + 1) * (β - 3)) ^ 2 = (β + 1) * (β - 3) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  field_simp; linear_combination -hsq

/-- For $\beta > 3$, `logisticPeriodTwoMinus β` has minimal period $2$ under $L_\beta$. -/
theorem minimalPeriod_logisticMap_logisticPeriodTwoMinus {β : ℝ} (hβ : 3 < β) :
    minimalPeriod (logisticMap β) (logisticPeriodTwoMinus β) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine minimalPeriod_eq_prime ?_ ?_
  · change logisticMap β (logisticMap β (logisticPeriodTwoMinus β)) = logisticPeriodTwoMinus β
    rw [logisticMap_logisticPeriodTwoMinus hβ, logisticMap_logisticPeriodTwoPlus hβ]
  · rw [IsFixedPt, logisticMap_logisticPeriodTwoMinus hβ]
    exact (logisticPeriodTwoMinus_lt_logisticPeriodTwoPlus hβ).ne'

/-- For $\beta > 3$, `logisticPeriodTwoPlus β` has minimal period $2$ under $L_\beta$. -/
theorem minimalPeriod_logisticMap_logisticPeriodTwoPlus {β : ℝ} (hβ : 3 < β) :
    minimalPeriod (logisticMap β) (logisticPeriodTwoPlus β) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine minimalPeriod_eq_prime ?_ ?_
  · change logisticMap β (logisticMap β (logisticPeriodTwoPlus β)) = logisticPeriodTwoPlus β
    rw [logisticMap_logisticPeriodTwoPlus hβ, logisticMap_logisticPeriodTwoMinus hβ]
  · rw [IsFixedPt, logisticMap_logisticPeriodTwoPlus hβ]
    exact (logisticPeriodTwoMinus_lt_logisticPeriodTwoPlus hβ).ne

/-- For $\beta > 3$, a real point $x \in \mathbb{R}$ has minimal period $2$ under $L_\beta$ if and
only if $x$ is one of the two period-2 orbit points `logisticPeriodTwoMinus β` or
`logisticPeriodTwoPlus β`. -/
theorem minimalPeriod_logisticMap_eq_two_iff {β x : ℝ} (hβ : 3 < β) :
    minimalPeriod (logisticMap β) x = 2 ↔
      x = logisticPeriodTwoMinus β ∨ x = logisticPeriodTwoPlus β := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨hper, hnotfix⟩ := minimalPeriod_eq_prime_iff.mp hmin
    have hsub : (logisticMap β)^[2] x - x = 0 := sub_eq_zero.mpr hper
    rw [logisticMap_iterate_two_sub_self] at hsub
    have hβ0 : β ≠ 0 := by linarith
    have hx0 : x ≠ 0 := fun hx ↦ hnotfix (by rw [IsFixedPt, hx, logisticMap_zero])
    have hxfix : β * x - (β - 1) ≠ 0 := fun hfx ↦ hnotfix <| by
      rw [show x = logisticFixedPt β by rw [logisticFixedPt_apply, eq_div_iff hβ0]; linarith]
      exact isFixedPt_logisticMap_logisticFixedPt hβ0
    rcases mul_eq_zero.mp hsub with hleft | hquad
    · rcases mul_eq_zero.mp hleft with hnegx | hfx
      · exact absurd (neg_eq_zero.mp hnegx) hx0
      · exact absurd hfx hxfix
    · exact eq_periodTwoMinus_or_plus_of_quad hβ hquad
  · rintro (rfl | rfl)
    · exact minimalPeriod_logisticMap_logisticPeriodTwoMinus hβ
    · exact minimalPeriod_logisticMap_logisticPeriodTwoPlus hβ

private lemma rpow_one_third_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x ^ (1 / 3 : ℝ) :=
  Real.rpow_nonneg hx (1 / 3 : ℝ)

private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Cardano cubic identity `(a^{1/3} + b^{1/3})^3 = a + b + 3p(a^{1/3} + b^{1/3})` when
`a, b, p ≥ 0` and `a * b = p ^ 3`. -/
theorem add_rpow_one_third_cubed {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hab : a * b = p ^ 3) :
    (a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ)) ^ 3 =
      a + b + 3 * p * (a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ)) := by
  let u := a ^ (1 / 3 : ℝ); let v := b ^ (1 / 3 : ℝ)
  have hu : u ^ 3 = a := rpow_one_third_cubed ha
  have hv : v ^ 3 = b := rpow_one_third_cubed hb
  have huv_nn : 0 ≤ u * v := mul_nonneg (rpow_one_third_nonneg ha) (rpow_one_third_nonneg hb)
  have hcub : (u * v) ^ 3 = p ^ 3 := by rw [mul_pow, hu, hv, hab]
  have huv : u * v = p := by
    by_contra hne
    have hfac : (u * v - p) * ((u * v) ^ 2 + u * v * p + p ^ 2) = 0 := by linear_combination hcub
    rcases mul_eq_zero.mp hfac with h1 | h2 <;>
      [exact hne (sub_eq_zero.mp h1); exact hne (by nlinarith)]
  linear_combination hu + hv + 3 * (u + v) * huv

/-- Strict monotonicity of `x ↦ x ^ 3` on `[0, ∞)`. -/
theorem lt_of_pow_three_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 < b ^ 3) :
    a < b := by
  by_contra! hle; nlinarith [show b ^ 2 ≤ a ^ 2 by nlinarith]

/-- Uniqueness of a root `t₀` of `t ^ 3 - c * t = d` when `4 * c < 3 * t₀ ^ 2`. -/
theorem eq_of_depressed_cubic_eq {c d t t₀ : ℝ} (hc : 4 * c < 3 * t₀ ^ 2)
    (ht : t ^ 3 - c * t = d) (ht₀ : t₀ ^ 3 - c * t₀ = d) : t = t₀ := by
  have hfac : (t - t₀) * (t ^ 2 + t * t₀ + t₀ ^ 2 - c) =
      (t ^ 3 - c * t) - (t₀ ^ 3 - c * t₀) := by ring
  rw [ht, ht₀, sub_self] at hfac
  have hpos : 0 < t ^ 2 + t * t₀ + t₀ ^ 2 - c := by nlinarith [sq_nonneg (t + t₀ / 2)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')

/-- Interval enclosure `a < t ∧ t < b` for a root `t` of `t ^ 3 - c * t = d` on a strictly
increasing region of `x ↦ x ^ 3 - c * x`. -/
theorem depressed_cubic_bounds {c d a b t : ℝ}
    (hca : c < t ^ 2 + t * a + a ^ 2) (hcb : c < b ^ 2 + b * t + t ^ 2)
    (ht : t ^ 3 - c * t = d) (ha : a ^ 3 - c * a < d) (hb : d < b ^ 3 - c * b) :
    a < t ∧ t < b := by
  have hfa : (t - a) * (t ^ 2 + t * a + a ^ 2 - c) = (t ^ 3 - c * t) - (a ^ 3 - c * a) := by ring
  have hfb : (b - t) * (b ^ 2 + b * t + t ^ 2 - c) = (b ^ 3 - c * b) - (t ^ 3 - c * t) := by ring
  exact ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩

end LogisticFixedAndPeriodTwo

end Papers.arxiv_2604_13124
