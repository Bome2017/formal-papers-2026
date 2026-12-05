module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Xinpeng Wen, "On three
   problems about well-filteredness of $T_0$-spaces", arXiv:2607.06308,
   https://arxiv.org/abs/2607.06308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.CoSober
public import Mathlib.Data.PNat.Basic

import Mathlib.Data.PNat.Interval

/-!
# Johnstone's DCPO with a Top Element and Non-Well-Filtered Scott Spaces

This module formalizes Johnstone's directed-complete poset $\mathbb{J}$, its Scott space
$\Sigma \mathbb{J}$, the topped dcpo $\mathbb{J}_\top = \mathbb{J} \cup \{\top\}$, and the
coarsened topology $\tau = \sigma(\mathbb{J}_\top) \setminus \{\{\top\}\}$ in Lean with standard
axioms. We classify $\mathrm{Irr}_c$ and $Q$ for $\Sigma \mathbb{J}$ and $\Sigma \mathbb{J}_\top$,
prove $\upsilon(\mathbb{J}_\top) \subsetneqq \tau \subsetneqq \sigma(\mathbb{J}_\top)$ with
$(\mathbb{J}_\top, \tau)$ order-compatible, sober, and well-filtered while $\Sigma \mathbb{J}_\top$
is not well-filtered, and deduce the affirmative answer to Question C.

## Main declarations

- `Papers.arxiv_2607_06308.JohnstoneDcpo`, `Papers.arxiv_2607_06308.johnstoneMax`,
  `Papers.arxiv_2607_06308.mem_johnstoneMax_iff_isMax`: Johnstone's dcpo $\mathbb{J}$ and its set
  $\mathbb{J}_{\max}$ of maximal elements.
- `Papers.arxiv_2607_06308.exists_tail_johnstoneMax_subset_of_isOpen`,
  `Papers.arxiv_2607_06308.irreducibleCloseds_withScott_johnstoneDcpo`,
  `Papers.arxiv_2607_06308.nonemptyCompactSaturateds_withScott_johnstoneDcpo`,
  `Papers.arxiv_2607_06308.not_isWellFilteredSpace_withScott_johnstoneDcpo`: conclusions (1)–(4)
  for $\Sigma \mathbb{J}$.
- `Papers.arxiv_2607_06308.instIsDirectedCompleteWithTopJohnstoneDcpo`,
  `Papers.arxiv_2607_06308.isOpen_singleton_top_scott`,
  `Papers.arxiv_2607_06308.johnstoneTopTopology`,
  `Papers.arxiv_2607_06308.isOpen_johnstoneTopTopology_iff`,
  `Papers.arxiv_2607_06308.irreducibleCloseds_withScott_withTop_johnstoneDcpo`,
  `Papers.arxiv_2607_06308.nonemptyCompactSaturateds_withScott_withTop_johnstoneDcpo`,
  `Papers.arxiv_2607_06308.scott_lt_johnstoneTopTopology`,
  `Papers.arxiv_2607_06308.johnstoneTopTopology_lt_upper`,
  `Papers.arxiv_2607_06308.quasiSober_johnstoneTopTopology`,
  `Papers.arxiv_2607_06308.isWellFilteredSpace_johnstoneTopTopology`,
  `Papers.arxiv_2607_06308.not_isWellFilteredSpace_withScott_withTop_johnstoneDcpo`: topology
  $\tau$ on $\mathbb{J}_\top$ and conclusions (a)–(e).
- `Papers.arxiv_2607_06308.exists_wellFiltered_not_wellFiltered_scott`,
  `Papers.arxiv_2607_06308.exists_dcpo_topology_wellFiltered_scott_not_wellFiltered`: affirmative
  answer to Question C in topological and dcpo-model forms.

## Source correspondence

Formalizes Section 3 (Question C and Example 3.10, lines 473–523) of `arXiv:2607.06308v1`:

- `\label{exam-order-compatible-d-topology-on-complete-lattice-is-not-WF}` (Example 3.10):
  `JohnstoneDcpo`, `instPartialOrderJohnstoneDcpo`, `instIsDirectedCompleteJohnstoneDcpo`,
  `johnstoneMax`, `mem_johnstoneMax_iff_isMax`, `exists_tail_johnstoneMax_subset_of_isOpen`,
  `irreducibleCloseds_withScott_johnstoneDcpo`, `nonemptyCompactSaturateds_withScott_johnstoneDcpo`,
  `not_isWellFilteredSpace_withScott_johnstoneDcpo`,
  `instIsDirectedCompleteWithTopJohnstoneDcpo`, `isOpen_singleton_top_scott`,
  `johnstoneTopTopology`, `isOpen_johnstoneTopTopology_iff`, `t0Space_johnstoneTopTopology`,
  `closure_singleton_johnstoneTopTopology`, `irreducibleCloseds_withScott_withTop_johnstoneDcpo`,
  `nonemptyCompactSaturateds_withScott_withTop_johnstoneDcpo`, `scott_lt_johnstoneTopTopology`,
  `johnstoneTopTopology_lt_upper`, `irreducibleCloseds_johnstoneTopTopology`,
  `quasiSober_johnstoneTopTopology`, `isWellFilteredSpace_johnstoneTopTopology`,
  `not_isWellFilteredSpace_withScott_withTop_johnstoneDcpo`.
- Question C (lines 478, 487): `exists_wellFiltered_not_wellFiltered_scott`,
  `exists_dcpo_topology_wellFiltered_scott_not_wellFiltered`.

## Formalization Notes

In `arXiv:2607.06308v1`, Example 3.10(c) (line 512), the proof text takes
$A = \{(1, n) : n \in \mathbb{N}^+\}$ and states that $A$ is a Scott-closed subset of
$\mathbb{J}_\top$. Because $\bigvee^\uparrow_{n \in \mathbb{N}^+} (1, n) = (1, \infty) \notin A$,
$A$ is not Scott-closed in $\mathbb{J}_\top$ (`not_isClosed_columnOne_withScott`). Statement (c)
$\upsilon(\mathbb{J}_\top) \subsetneqq \tau \subsetneqq \sigma(\mathbb{J}_\top)$ holds unchanged,
as proved in `johnstoneTopTopology_lt_upper` using the Scott-closed lower diagonal
$C = \{(n, k) \in \mathbb{J} : k \in \mathbb{N}^+,\, k \le n\}$.
-/

@[expose] public section

open Filter Function Order Set TopologicalSpace Topology
open Topology (WithScott WithUpper)
open Topology.WithScott (toScott ofScott)

namespace Papers.arxiv_2607_06308

/-! ### 1. Johnstone's Directed-Complete Poset $\mathbb{J}$ -/

/-- Johnstone's directed-complete poset $\mathbb{J} = \mathbb{N}^+ \times (\mathbb{N}^+ \cup
\{\infty\})$. -/
@[ext]
structure JohnstoneDcpo where
  /-- Column index $j \in \mathbb{N}^+$. -/
  fst : ℕ+
  /-- Vertical coordinate $k \in \mathbb{N}^+ \cup \{\infty\}$. -/
  snd : WithTop ℕ+
  deriving DecidableEq

/-- Canonical point $(1, 1)$ in `JohnstoneDcpo`. -/
instance instInhabitedJohnstoneDcpo : Inhabited JohnstoneDcpo := ⟨⟨1, (1 : ℕ+)⟩⟩

private def johnstoneDcpoEquivProd : JohnstoneDcpo ≃ ℕ+ × WithTop ℕ+ where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

/-- `JohnstoneDcpo` is countable. -/
instance instCountableJohnstoneDcpo : Countable JohnstoneDcpo :=
  johnstoneDcpoEquivProd.countable_iff.mpr inferInstance

/-- `JohnstoneDcpo` has at least two distinct elements. -/
instance instNontrivialJohnstoneDcpo : Nontrivial JohnstoneDcpo :=
  ⟨⟨⟨1, (1 : ℕ+)⟩, ⟨2, (1 : ℕ+)⟩, fun h ↦
    (by decide : (1 : ℕ+) ≠ 2) (congrArg JohnstoneDcpo.fst h)⟩⟩

/-- Johnstone's partial order on $\mathbb{J}$: $(j, k) \le (m, n)$ iff either $j = m$ and $k \le n$,
or $n = \infty$ and $k \le m$. -/
instance instLEJohnstoneDcpo : LE JohnstoneDcpo where
  le a b := (a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ (b.snd = ⊤ ∧ a.snd ≤ (b.fst : WithTop ℕ+))

/-- Explicit formula for the order relation on `JohnstoneDcpo`. -/
theorem JohnstoneDcpo.le_def (a b : JohnstoneDcpo) :
    (a ≤ b) = ((a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ (b.snd = ⊤ ∧ a.snd ≤ (b.fst : WithTop ℕ+))) :=
  rfl

@[grind =]
theorem JohnstoneDcpo.le_iff {a b : JohnstoneDcpo} :
    a ≤ b ↔ (a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ (b.snd = ⊤ ∧ a.snd ≤ (b.fst : WithTop ℕ+)) :=
  Iff.rfl

private lemma johnstone_eq_of_snd_eq_top_of_le {a b : JohnstoneDcpo} (ha : a.snd = ⊤)
    (hab : a ≤ b) : a = b := by
  rcases JohnstoneDcpo.le_iff.mp hab with ⟨hfst, hsnd⟩ | ⟨_, hsnd⟩
  · exact JohnstoneDcpo.ext hfst (ha.trans (top_unique (ha ▸ hsnd)).symm)
  · exact False.elim (WithTop.coe_ne_top (top_unique (ha ▸ hsnd)))

/-- `JohnstoneDcpo` is a partially ordered set under Johnstone's ordering. -/
instance instPartialOrderJohnstoneDcpo : PartialOrder JohnstoneDcpo where
  le := (· ≤ ·)
  le_refl _ := by exact Or.inl ⟨rfl, le_rfl⟩
  le_trans _ b _ hab hbc := by
    rcases JohnstoneDcpo.le_iff.mp hab with ⟨hf1, hs1⟩ | ⟨hbtop, has⟩
    · rcases JohnstoneDcpo.le_iff.mp hbc with ⟨hf2, hs2⟩ | ⟨hctop, hbs⟩
      · exact Or.inl ⟨hf1.trans hf2, hs1.trans hs2⟩
      · exact Or.inr ⟨hctop, hs1.trans hbs⟩
    · obtain rfl := johnstone_eq_of_snd_eq_top_of_le hbtop hbc
      exact Or.inr ⟨hbtop, has⟩
  le_antisymm _ _ hab hba := by
    rcases JohnstoneDcpo.le_iff.mp hab with ⟨hf1, hs1⟩ | ⟨hbtop, _⟩
    · rcases JohnstoneDcpo.le_iff.mp hba with ⟨_, hs2⟩ | ⟨hatop, _⟩
      · exact JohnstoneDcpo.ext hf1 (le_antisymm hs1 hs2)
      · exact johnstone_eq_of_snd_eq_top_of_le hatop hab
    · exact (johnstone_eq_of_snd_eq_top_of_le hbtop hba).symm

/-- Every element `(j, y)` of `JohnstoneDcpo` lies below the column top `(j, ⊤)`. -/
theorem JohnstoneDcpo.le_mk_top_fst (x : JohnstoneDcpo) : x ≤ ⟨x.fst, ⊤⟩ := Or.inl ⟨rfl, le_top⟩

/-- If `x ≤ y` in `JohnstoneDcpo` and `y.snd ≠ ⊤`, then `x.fst = y.fst` and `x.snd ≤ y.snd`. -/
theorem JohnstoneDcpo.eq_fst_and_snd_le_of_le_of_snd_ne_top {x y : JohnstoneDcpo} (hxy : x ≤ y)
    (hy : y.snd ≠ ⊤) : x.fst = y.fst ∧ x.snd ≤ y.snd :=
  (JohnstoneDcpo.le_iff.mp hxy).resolve_right fun h ↦ hy h.1

/-- The set $\mathbb{J}_{\max} = \{(n, \infty) : n \in \mathbb{N}^+\}$ of infinite-height points. -/
def johnstoneMax : Set JohnstoneDcpo := {x : JohnstoneDcpo | x.snd = ⊤}

/-- Explicit set-builder formula for `johnstoneMax`. -/
theorem johnstoneMax_def : johnstoneMax = {x : JohnstoneDcpo | x.snd = ⊤} := rfl

@[simp, grind =]
theorem mem_johnstoneMax_iff {x : JohnstoneDcpo} : x ∈ johnstoneMax ↔ x.snd = ⊤ := Iff.rfl

/-- An element of `JohnstoneDcpo` belongs to `johnstoneMax` if and only if it is maximal. -/
theorem mem_johnstoneMax_iff_isMax {x : JohnstoneDcpo} : x ∈ johnstoneMax ↔ IsMax x := by
  rw [mem_johnstoneMax_iff]
  exact ⟨fun hx _ hxy ↦ (johnstone_eq_of_snd_eq_top_of_le hx hxy).ge, fun hx ↦
    congrArg JohnstoneDcpo.snd (johnstone_eq_of_snd_eq_top_of_le rfl (hx x.le_mk_top_fst)).symm⟩

/-- `johnstoneMax` is countably infinite. -/
theorem infinite_johnstoneMax : johnstoneMax.Infinite :=
  infinite_of_injective_forall_mem (f := fun n : ℕ+ ↦ (⟨n, ⊤⟩ : JohnstoneDcpo))
    (fun _ _ h ↦ congrArg JohnstoneDcpo.fst h) fun _ ↦ rfl

private lemma exists_max_of_bddAbove_pnat {S : Set ℕ+} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ m ∈ S, ∀ k ∈ S, k ≤ m := by
  obtain ⟨b, hb⟩ := hbdd
  have hfin : S.Finite := (Set.finite_Icc (1 : ℕ+) b).subset fun k hk ↦ ⟨k.2, hb hk⟩
  classical
  let F : Finset ℕ+ := hfin.toFinset
  have hFne : F.Nonempty := ⟨hne.some, hfin.mem_toFinset.mpr hne.some_mem⟩
  exact ⟨F.max' hFne, hfin.mem_toFinset.mp (Finset.max'_mem F hFne),
    fun k hk ↦ Finset.le_max' F k (hfin.mem_toFinset.mpr hk)⟩

private lemma isLUB_column_johnstoneDcpo (j : ℕ+) :
    IsLUB (Set.range fun k : ℕ+ ↦ (⟨j, (k : WithTop ℕ+)⟩ : JohnstoneDcpo)) ⟨j, ⊤⟩ := by
  refine ⟨by rintro _ ⟨k, rfl⟩; exact Or.inl ⟨rfl, le_top⟩, fun u hu ↦ ?_⟩
  by_cases hutop : u.snd = ⊤
  · by_cases hufst : u.fst = j
    · exact (JohnstoneDcpo.ext hufst hutop : u = ⟨j, ⊤⟩) ▸ le_rfl
    · rcases JohnstoneDcpo.le_iff.mp (hu ⟨u.fst + 1, rfl⟩) with ⟨hfst, _⟩ | ⟨_, hsnd⟩
      · exact False.elim (hufst hfst.symm)
      · exact False.elim ((PNat.lt_add_one_iff.mpr le_rfl).not_ge (WithTop.coe_le_coe.mp hsnd))
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hutop
    have hsnd := (JohnstoneDcpo.eq_fst_and_snd_le_of_le_of_snd_ne_top (hu ⟨r + 1, rfl⟩) hutop).2
    rw [← hr, WithTop.coe_le_coe] at hsnd
    exact False.elim ((PNat.lt_add_one_iff.mpr le_rfl).not_ge hsnd)

private lemma directed_johnstoneDcpo_trichotomy {D : Set JohnstoneDcpo} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) :
    (∃ u ∈ D, IsLUB D u) ∨ ∃ j : ℕ+, IsLUB D ⟨j, ⊤⟩ ∧
      ∀ k : ℕ+, ∃ r : ℕ+, k ≤ r ∧ (⟨j, (r : WithTop ℕ+)⟩ : JohnstoneDcpo) ∈ D := by
  by_cases htop : ∃ x ∈ D, x.snd = ⊤
  · obtain ⟨x, hxD, hxsnd⟩ := htop
    refine Or.inl ⟨x, hxD, ⟨fun y hyD ↦ ?_, fun _ hb ↦ hb hxD⟩⟩
    obtain ⟨z, _, hxz, hyz⟩ := hDdir x hxD y hyD
    exact hyz.trans ((mem_johnstoneMax_iff_isMax.mp hxsnd) hxz)
  · push Not at htop
    obtain ⟨x₀, hx₀D⟩ := hDne
    let j := x₀.fst
    have hcol : ∀ x ∈ D, x.fst = j := fun x hxD ↦ by
      obtain ⟨z, hzD, hxz, hx₀z⟩ := hDdir x hxD x₀ hx₀D
      exact (JohnstoneDcpo.eq_fst_and_snd_le_of_le_of_snd_ne_top hxz (htop z hzD)).1.trans
        (JohnstoneDcpo.eq_fst_and_snd_le_of_le_of_snd_ne_top hx₀z (htop z hzD)).1.symm
    let S : Set ℕ+ := {k : ℕ+ | (⟨j, (k : WithTop ℕ+)⟩ : JohnstoneDcpo) ∈ D}
    obtain ⟨k₀, hk₀⟩ := WithTop.ne_top_iff_exists.mp (htop x₀ hx₀D)
    have hSne : S.Nonempty := ⟨k₀, by
      change (⟨j, (k₀ : WithTop ℕ+)⟩ : JohnstoneDcpo) ∈ D
      rwa [show (⟨j, (k₀ : WithTop ℕ+)⟩ : JohnstoneDcpo) = x₀ from JohnstoneDcpo.ext rfl hk₀]⟩
    by_cases hSbdd : BddAbove S
    · obtain ⟨m, hmS, hmMax⟩ := exists_max_of_bddAbove_pnat hSne hSbdd
      refine Or.inl ⟨⟨j, (m : WithTop ℕ+)⟩, hmS, ⟨fun x hxD ↦ ?_, fun _ hb ↦ hb hmS⟩⟩
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (htop x hxD)
      have hxeq : (⟨j, (k : WithTop ℕ+)⟩ : JohnstoneDcpo) = x :=
        JohnstoneDcpo.ext (hcol x hxD).symm hk
      have hkS : k ∈ S := by change (⟨j, (k : WithTop ℕ+)⟩ : JohnstoneDcpo) ∈ D; rwa [hxeq]
      rw [← hxeq]; exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (hmMax k hkS)⟩
    · have hunb : ∀ k : ℕ+, ∃ r : ℕ+, k ≤ r ∧ (⟨j, (r : WithTop ℕ+)⟩ : JohnstoneDcpo) ∈ D :=
        fun k ↦ by_contra fun h ↦ by
          push Not at h
          exact hSbdd ⟨k, fun r hrS ↦ le_of_not_gt fun hkr ↦ h r hkr.le hrS⟩
      refine Or.inr ⟨j, ⟨fun x hxD ↦ (hcol x hxD) ▸ x.le_mk_top_fst, fun u hu ↦ ?_⟩, hunb⟩
      refine (isLUB_column_johnstoneDcpo j).2 ?_
      rintro _ ⟨k, rfl⟩
      obtain ⟨r, hkr, hrD⟩ := hunb k
      have hle_kr : (⟨j, (k : WithTop ℕ+)⟩ : JohnstoneDcpo) ≤ ⟨j, (r : WithTop ℕ+)⟩ :=
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr hkr⟩
      exact hle_kr.trans (hu hrD)

/-- `JohnstoneDcpo` is a directed-complete partial order (dcpo). -/
instance instIsDirectedCompleteJohnstoneDcpo : Order.IsDirectedComplete JohnstoneDcpo where
  exists_isLUB _ hDne hDdir := by
    rcases directed_johnstoneDcpo_trichotomy hDne hDdir with ⟨u, _, hu⟩ | ⟨j, hj, _⟩
    · exact ⟨u, hu⟩
    · exact ⟨⟨j, ⊤⟩, hj⟩

/-! ### 2. The Scott Space $\Sigma \mathbb{J}$ and Properties (1)–(4) -/

private abbrev jPt (j : ℕ+) (y : WithTop ℕ+) : WithScott JohnstoneDcpo := toScott ⟨j, y⟩

private lemma johnstone_withScott_cases (x : WithScott JohnstoneDcpo) :
    (x = jPt (ofScott x).fst ⊤ ∧ (ofScott x).snd = ⊤) ∨
      ∃ k : ℕ+, x = jPt (ofScott x).fst (k : WithTop ℕ+) ∧ (ofScott x).snd = (k : WithTop ℕ+) := by
  rcases eq_or_ne (ofScott x).snd ⊤ with htop | hne
  · exact Or.inl ⟨WithScott.ofScott_inj.mp (JohnstoneDcpo.ext rfl htop), htop⟩
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    exact Or.inr ⟨k, WithScott.ofScott_inj.mp (JohnstoneDcpo.ext rfl hk.symm), hk.symm⟩

/-- Characterization of Scott-open subsets of `JohnstoneDcpo`. -/
theorem isOpen_withScott_johnstoneDcpo_iff {U : Set (WithScott JohnstoneDcpo)} :
    IsOpen U ↔ IsUpperSet U ∧
      ∀ j : ℕ+, toScott ⟨j, ⊤⟩ ∈ U → ∃ k : ℕ+, toScott ⟨j, (k : WithTop ℕ+)⟩ ∈ U := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
  refine and_congr_right fun hUup ↦ ⟨fun hinacc j hjU ↦ ?_, fun hcol d hdne hddir a halub haU ↦ ?_⟩
  · let col : Set (WithScott JohnstoneDcpo) := Set.range fun k : ℕ+ ↦ jPt j (k : WithTop ℕ+)
    have hne : col.Nonempty := ⟨jPt j (1 : ℕ+), ⟨1, rfl⟩⟩
    have hdir : DirectedOn (· ≤ ·) col := by
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
      exact ⟨jPt j ((max k₁ k₂ : ℕ+) : WithTop ℕ+), ⟨max k₁ k₂, rfl⟩,
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left k₁ k₂)⟩,
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right k₁ k₂)⟩⟩
    obtain ⟨_, ⟨k, rfl⟩, hkU⟩ := hinacc hne hdir (isLUB_column_johnstoneDcpo j) hjU
    exact ⟨k, hkU⟩
  · rcases directed_johnstoneDcpo_trichotomy (D := toScott ⁻¹' d) hdne hddir with
      ⟨u, hud, hulub⟩ | ⟨j, hjlub, hunb⟩
    · exact ⟨a, (halub.unique hulub : a = toScott u) ▸ hud, haU⟩
    · have haj : a = toScott ⟨j, ⊤⟩ := halub.unique hjlub
      obtain ⟨k, hkU⟩ := hcol j (haj ▸ haU)
      obtain ⟨r, hkr, hrd⟩ := hunb k
      have hle : jPt j (k : WithTop ℕ+) ≤ jPt j (r : WithTop ℕ+) :=
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr hkr⟩
      exact ⟨jPt j (r : WithTop ℕ+), hrd, hUup hle hkU⟩

/-- Characterization of Scott-closed subsets of `JohnstoneDcpo`. -/
theorem isClosed_withScott_johnstoneDcpo_iff {F : Set (WithScott JohnstoneDcpo)} :
    IsClosed F ↔ IsLowerSet F ∧
      ∀ j : ℕ+, (∀ k : ℕ+, toScott ⟨j, (k : WithTop ℕ+)⟩ ∈ F) → toScott ⟨j, ⊤⟩ ∈ F := by
  rw [← isOpen_compl_iff, isOpen_withScott_johnstoneDcpo_iff, isUpperSet_compl]
  refine and_congr_right fun _ ↦ ⟨fun h j hall ↦ by_contra fun hj ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h j hj; exact hk (hall k)
  · by_contra! hall; exact hj (h j fun k ↦ by_contra fun hk ↦ hall k hk)

private lemma isClosed_of_isLowerSet_of_exists_notMem {F : Set (WithScott JohnstoneDcpo)}
    (hlow : IsLowerSet F) (hmiss : ∀ j : ℕ+, ∃ k : ℕ+, jPt j (k : WithTop ℕ+) ∉ F) :
    IsClosed F :=
  isClosed_withScott_johnstoneDcpo_iff.mpr ⟨hlow, fun j hall ↦
    let ⟨k, hk⟩ := hmiss j; False.elim (hk (hall k))⟩

/-- Every nonempty Scott-open subset of `JohnstoneDcpo` contains a cofinite tail
`{(n, ⊤) : m ≤ n}` of `johnstoneMax`. -/
theorem exists_tail_johnstoneMax_subset_of_isOpen
    {U : Set (WithScott JohnstoneDcpo)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ m : ℕ+, ∀ n : ℕ+, m ≤ n → toScott ⟨n, ⊤⟩ ∈ U := by
  obtain ⟨hUup, hcol⟩ := isOpen_withScott_johnstoneDcpo_iff.mp hU
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨m, hmU⟩ := hcol (ofScott x).fst (hUup (ofScott x).le_mk_top_fst hxU)
  exact ⟨m, fun n hmn ↦ hUup (Or.inr ⟨rfl, WithTop.coe_le_coe.mpr hmn⟩) hmU⟩

private lemma subset_of_isPreirreducible_biUnion_isClosed {X ι : Type*} [TopologicalSpace X]
    {F : Set X} (hFne : F.Nonempty) (hFpre : IsPreirreducible F) (s : Finset ι) (C : ι → Set X)
    (hC : ∀ i ∈ s, IsClosed (C i)) (hsub : F ⊆ ⋃ i ∈ s, C i) : ∃ i ∈ s, F ⊆ C i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, subset_empty_iff] at hsub
    exact False.elim (hFne.ne_empty hsub)
  | insert a t _ ih =>
    have hsub' : F ⊆ C a ∪ ⋃ i ∈ t, C i := fun x hx ↦ by
      rcases mem_iUnion₂.mp (hsub hx) with ⟨i, hi, hxi⟩
      exact (Finset.mem_insert.mp hi).elim (fun h ↦ Or.inl (h ▸ hxi))
        fun hit ↦ Or.inr (mem_iUnion₂.mpr ⟨i, hit, hxi⟩)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFpre (C a) (⋃ i ∈ t, C i)
        (hC a (Finset.mem_insert_self a t))
        (t.finite_toSet.isClosed_biUnion fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))
        hsub' with hFa | hFt
    · exact ⟨a, Finset.mem_insert_self a t, hFa⟩
    · obtain ⟨i, hit, hFi⟩ := ih (fun i hi ↦ hC i (Finset.mem_insert_of_mem hi)) hFt
      exact ⟨i, Finset.mem_insert_of_mem hit, hFi⟩

private lemma isClosed_noTop_filter_of_isClosed {F : Set (WithScott JohnstoneDcpo)}
    (hFcl : IsClosed F) (P : ℕ+ → Prop) :
    IsClosed {x ∈ F | jPt (ofScott x).fst ⊤ ∉ F ∧ P (ofScott x).fst} := by
  obtain ⟨hFlow, hFcol⟩ := isClosed_withScott_johnstoneDcpo_iff.mp hFcl
  refine isClosed_withScott_johnstoneDcpo_iff.mpr ⟨fun y z hzy ⟨hyF, hyntop, hyP⟩ ↦ ?_,
    fun j hall ↦ False.elim ((hall 1).2.1 (hFcol j fun k ↦ (hall k).1))⟩
  have hysnd : (ofScott y).snd ≠ ⊤ := fun htop ↦ hyntop
    ((WithScott.ofScott_inj.mp (JohnstoneDcpo.ext rfl htop.symm) : jPt (ofScott y).fst ⊤ = y) ▸ hyF)
  have hzfst := (JohnstoneDcpo.eq_fst_and_snd_le_of_le_of_snd_ne_top hzy hysnd).1
  exact ⟨hFlow hzy hyF, hzfst ▸ hyntop, hzfst ▸ hyP⟩

/-- The irreducible closed subsets of the Scott space $\Sigma \mathbb{J}$ are precisely the point
closures $\overline{\{x\}} = \downarrow_{\mathbb{J}} x$ together with $\mathbb{J}$ itself. -/
theorem irreducibleCloseds_withScott_johnstoneDcpo :
    irreducibleCloseds (WithScott JohnstoneDcpo) =
      (Set.range fun x : WithScott JohnstoneDcpo ↦ Set.Iic x) ∪ {Set.univ} := by
  ext F; simp only [mem_irreducibleCloseds_iff, mem_union, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨hFcl, hFirr⟩
    by_cases hFuniv : F = Set.univ
    · exact Or.inr hFuniv
    · left
      obtain ⟨hFlow, hFcol⟩ := isClosed_withScott_johnstoneDcpo_iff.mp hFcl
      obtain ⟨m, hm⟩ := exists_tail_johnstoneMax_subset_of_isOpen hFcl.isOpen_compl
        (nonempty_iff_ne_empty.mpr fun h0 ↦ hFuniv (compl_empty_iff.mp h0))
      let M : Set ℕ+ := {n : ℕ+ | jPt n ⊤ ∈ F}
      have hMfin : M.Finite := (Set.finite_Icc (1 : ℕ+) m).subset fun n hn ↦
        ⟨n.2, le_of_not_gt fun hlt ↦ hm n hlt.le hn⟩
      let G₀ := {x ∈ F | jPt (ofScott x).fst ⊤ ∉ F ∧ True}
      classical
      have hFcov : F ⊆ G₀ ∪ ⋃ n ∈ M, Set.Iic (jPt n ⊤) := fun x hxF ↦
        if htop : jPt (ofScott x).fst ⊤ ∈ F then
          Or.inr (mem_iUnion₂.mpr ⟨(ofScott x).fst, htop, (ofScott x).le_mk_top_fst⟩)
        else Or.inl ⟨hxF, htop, trivial⟩
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFirr.isPreirreducible G₀
          (⋃ n ∈ M, Set.Iic (jPt n ⊤)) (isClosed_noTop_filter_of_isClosed hFcl (fun _ ↦ True))
          (hMfin.isClosed_biUnion fun _ _ ↦ isClosed_Iic) hFcov with hFG₀ | hFM
      · obtain ⟨x₀, hx₀F⟩ := hFirr.nonempty
        let j₀ : ℕ+ := (ofScott x₀).fst
        let G₁ := {x ∈ F | jPt (ofScott x).fst ⊤ ∉ F ∧ (ofScott x).fst = j₀}
        let G₂ := {x ∈ F | jPt (ofScott x).fst ⊤ ∉ F ∧ (ofScott x).fst ≠ j₀}
        have hFsplit : F ⊆ G₁ ∪ G₂ := fun x hxF ↦
          if hj : (ofScott x).fst = j₀ then Or.inl ⟨hxF, (hFG₀ hxF).2.1, hj⟩
          else Or.inr ⟨hxF, (hFG₀ hxF).2.1, hj⟩
        rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFirr.isPreirreducible G₁ G₂
            (isClosed_noTop_filter_of_isClosed hFcl (· = j₀))
            (isClosed_noTop_filter_of_isClosed hFcl (· ≠ j₀)) hFsplit with hFG₁ | hFG₂
        · let S : Set ℕ+ := {k : ℕ+ | jPt j₀ (k : WithTop ℕ+) ∈ F}
          have hxFin : ∀ x ∈ F, ∃ k : ℕ+, x = jPt j₀ (k : WithTop ℕ+) := fun x hxF ↦ by
            rcases johnstone_withScott_cases x with ⟨hxeq, _⟩ | ⟨k, hxeq, _⟩
            · exact False.elim ((hFG₁ hxF).2.1 (hxeq ▸ hxF))
            · exact ⟨k, (hFG₁ hxF).2.2 ▸ hxeq⟩
          obtain ⟨k₀, hk₀⟩ := hxFin x₀ hx₀F
          have hSne : S.Nonempty := ⟨k₀, by change jPt j₀ (k₀ : WithTop ℕ+) ∈ F; rwa [← hk₀]⟩
          have hSbdd : BddAbove S := by
            by_contra hunb
            refine (hFG₁ hx₀F).2.1 (hFcol j₀ fun k ↦ ?_)
            have hnotub : ¬ k ∈ upperBounds S := fun hk ↦ hunb ⟨k, hk⟩
            rw [mem_upperBounds] at hnotub; push Not at hnotub
            obtain ⟨r, hrS, hkr⟩ := hnotub
            have hle : jPt j₀ (k : WithTop ℕ+) ≤ jPt j₀ (r : WithTop ℕ+) :=
              Or.inl ⟨rfl, WithTop.coe_le_coe.mpr hkr.le⟩
            exact hFlow hle hrS
          obtain ⟨kMax, hkMaxS, hkMax⟩ := exists_max_of_bddAbove_pnat hSne hSbdd
          refine ⟨jPt j₀ (kMax : WithTop ℕ+), Subset.antisymm (hFlow.Iic_subset hkMaxS)
            fun x hxF ↦ ?_⟩
          obtain ⟨k, rfl⟩ := hxFin x hxF
          exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (hkMax k hxF)⟩
        · exact False.elim ((hFG₂ hx₀F).2.2 rfl)
      · classical
        obtain ⟨n, hnFin, hFn⟩ := subset_of_isPreirreducible_biUnion_isClosed hFirr.nonempty
          hFirr.isPreirreducible hMfin.toFinset (fun n ↦ Set.Iic (jPt n ⊤))
          (fun _ _ ↦ isClosed_Iic) (by simpa using hFM)
        exact ⟨jPt n ⊤, Subset.antisymm (hFlow.Iic_subset (hMfin.mem_toFinset.mp hnFin)) hFn⟩
  · rintro (⟨x, rfl⟩ | rfl)
    · rw [← Topology.IsScott.closure_singleton]; exact closure_singleton_mem_irreducibleCloseds x
    · refine ⟨isClosed_univ, univ_nonempty, fun U₁ U₂ hU₁ hU₂ h₁ h₂ ↦ ?_⟩
      obtain ⟨m₁, hm₁⟩ := exists_tail_johnstoneMax_subset_of_isOpen hU₁ (by simpa using h₁)
      obtain ⟨m₂, hm₂⟩ := exists_tail_johnstoneMax_subset_of_isOpen hU₂ (by simpa using h₂)
      exact ⟨jPt (max m₁ m₂) ⊤, trivial,
        hm₁ (max m₁ m₂) (le_max_left m₁ m₂), hm₂ (max m₁ m₂) (le_max_right m₁ m₂)⟩

/-- Johnstone's theorem (1981): the Scott space $\Sigma \mathbb{J}$ is not quasi-sober. -/
theorem not_quasiSober_withScott_johnstoneDcpo : ¬ QuasiSober (WithScott JohnstoneDcpo) := by
  intro hQS
  have huniv : (Set.univ : Set (WithScott JohnstoneDcpo)) ∈
      irreducibleCloseds (WithScott JohnstoneDcpo) := by
    rw [irreducibleCloseds_withScott_johnstoneDcpo]; exact Or.inr rfl
  obtain ⟨x, hx⟩ := @QuasiSober.sober _ _ hQS Set.univ huniv.2 huniv.1
  rw [IsGenericPoint, Topology.IsScott.closure_singleton] at hx
  have hmem : jPt ((ofScott x).fst + 1) ⊤ ∈ Set.Iic x := hx.symm ▸ trivial
  have heq := johnstone_eq_of_snd_eq_top_of_le rfl hmem
  exact (PNat.lt_add_one_iff.mpr le_rfl).ne' (congrArg JohnstoneDcpo.fst heq)

private lemma stableUnderGeneralization_iff_isUpperSet_of_closure_eq_Iic {P : Type*}
    [PartialOrder P] [TopologicalSpace P] (hcl : ∀ x : P, closure ({x} : Set P) = Set.Iic x)
    {K : Set P} :
    StableUnderGeneralization K ↔ IsUpperSet K := by
  refine ⟨fun h x y hxy hxK ↦ ?_, fun h x y hxy hxK ↦ ?_⟩
  · exact h (specializes_iff_mem_closure.mpr (by rw [hcl y]; exact hxy)) hxK
  · have hmem := specializes_iff_mem_closure.mp hxy
    rw [hcl y] at hmem
    exact h hmem hxK

private lemma exists_min_pnat {S : Set ℕ+} (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ k ∈ S, m ≤ k := by
  obtain ⟨b, hb⟩ := hne
  have hfin : (Set.Icc 1 b ∩ S).Finite := (Set.finite_Icc 1 b).subset inter_subset_left
  classical
  let F : Finset ℕ+ := hfin.toFinset
  have hFne : F.Nonempty := ⟨b, hfin.mem_toFinset.mpr ⟨⟨b.2, le_rfl⟩, hb⟩⟩
  refine ⟨F.min' hFne, (hfin.mem_toFinset.mp (Finset.min'_mem F hFne)).2, fun k hk ↦ ?_⟩
  by_cases hkb : k ≤ b
  · exact Finset.min'_le F k (hfin.mem_toFinset.mpr ⟨⟨k.2, hkb⟩, hk⟩)
  · exact (Finset.min'_le F b (hfin.mem_toFinset.mpr ⟨⟨b.2, le_rfl⟩, hb⟩)).trans (le_of_not_ge hkb)

private lemma upperClosure_finset_mem_nonemptyCompactSaturateds_withScott {P : Type*}
    [PartialOrder P] {F : Finset (WithScott P)} (hFne : F.Nonempty) :
    (upperClosure (F : Set (WithScott P)) : Set (WithScott P)) ∈
      nonemptyCompactSaturateds (WithScott P) := by
  have hker : nhdsKer (F : Set (WithScott P)) =
      (upperClosure (F : Set (WithScott P)) : Set (WithScott P)) := by
    ext y; rw [mem_nhdsKer_iff_specializes, SetLike.mem_coe, mem_upperClosure]
    simp_rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
  rw [← hker]
  exact ⟨(Finset.coe_nonempty.mpr hFne).mono subset_nhdsKer,
    F.finite_toSet.isCompact.isCompactSaturated_nhdsKer⟩

/-- The nonempty compact saturated subsets of the Scott space $\Sigma \mathbb{J}$ are precisely the
nonempty subsets of $\mathbb{J}_{\max}$ together with the upper closures $\uparrow F$ of nonempty
finite subsets $F \subseteq \mathbb{J}$. -/
theorem nonemptyCompactSaturateds_withScott_johnstoneDcpo :
    nonemptyCompactSaturateds (WithScott JohnstoneDcpo) =
      {K | K.Nonempty ∧ K ⊆ ofScott ⁻¹' johnstoneMax} ∪
        {K | ∃ F : Finset (WithScott JohnstoneDcpo), F.Nonempty ∧
          K = (upperClosure (F : Set (WithScott JohnstoneDcpo)) :
            Set (WithScott JohnstoneDcpo))} := by
  ext K; simp only [mem_nonemptyCompactSaturateds_iff, mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hKne, hKcs⟩
    have hKup : IsUpperSet K :=
      (stableUnderGeneralization_iff_isUpperSet_of_closure_eq_Iic
        (fun _ ↦ Topology.IsScott.closure_singleton)).mp hKcs.stableUnderGeneralization
    by_cases hsubMax : K ⊆ ofScott ⁻¹' johnstoneMax
    · exact Or.inl ⟨hKne, hsubMax⟩
    · right
      let J : Set ℕ+ := {j : ℕ+ | ∃ k : ℕ+, jPt j (k : WithTop ℕ+) ∈ K}
      have hJne : J.Nonempty := by
        rw [Set.not_subset] at hsubMax
        obtain ⟨x₀, hx₀K, hx₀not⟩ := hsubMax
        rcases johnstone_withScott_cases x₀ with ⟨_, htop⟩ | ⟨k₀, hxeq, _⟩
        · exact False.elim (hx₀not htop)
        · exact ⟨(ofScott x₀).fst, k₀, hxeq ▸ hx₀K⟩
      have hmin_ex : ∀ j : J, ∃ m : ℕ+, jPt j.1 (m : WithTop ℕ+) ∈ K ∧
          ∀ k : ℕ+, jPt j.1 (k : WithTop ℕ+) ∈ K → m ≤ k :=
        fun j ↦ exists_min_pnat (S := {k : ℕ+ | jPt j.1 (k : WithTop ℕ+) ∈ K}) j.2
      choose kMin hkMin_mem hkMin_le using hmin_ex
      let C_except (j : ℕ+) : Set (WithScott JohnstoneDcpo) :=
        {x | ∃ (hj' : (ofScott x).fst ∈ J), (ofScott x).fst ≠ j ∧
          ∃ k : ℕ+, (ofScott x).snd = (k : WithTop ℕ+) ∧ k ≤ kMin ⟨(ofScott x).fst, hj'⟩}
      have hC_closed : ∀ j : ℕ+, IsClosed (C_except j) := fun j ↦ by
        refine isClosed_of_isLowerSet_of_exists_notMem (fun y z hzy ⟨hjy, hney, k, hky, hkle⟩ ↦ ?_)
          fun c ↦ ?_
        · have hysnd : (ofScott y).snd ≠ ⊤ := hky ▸ WithTop.coe_ne_top
          obtain ⟨hzfst, hzsnd⟩ :=
            JohnstoneDcpo.eq_fst_and_snd_le_of_le_of_snd_ne_top hzy hysnd
          have hzsnd' : (ofScott z).snd ≤ (k : WithTop ℕ+) := hky ▸ hzsnd
          rcases johnstone_withScott_cases z with ⟨_, htop⟩ | ⟨r, _, hr⟩
          · exact False.elim (WithTop.coe_ne_top (top_unique (htop ▸ hzsnd')))
          · have hrk : r ≤ k := WithTop.coe_le_coe.mp (hr ▸ hzsnd')
            have hsub : (⟨(ofScott z).fst, hzfst ▸ hjy⟩ : J) = ⟨(ofScott y).fst, hjy⟩ :=
              Subtype.ext hzfst
            exact ⟨hzfst ▸ hjy, hzfst ▸ hney, r, hr, hrk.trans (hsub ▸ hkle)⟩
        · by_cases hjc : c ∈ J
          · refine ⟨kMin ⟨c, hjc⟩ + 1, fun ⟨_, _, r, hr, hrle⟩ ↦ ?_⟩
            have hreq : kMin ⟨c, hjc⟩ + 1 = r := WithTop.coe_injective
              (hr : ((kMin ⟨c, hjc⟩ + 1 : ℕ+) : WithTop ℕ+) = (r : WithTop ℕ+))
            exact (PNat.lt_add_one_iff.mpr le_rfl).not_ge (hreq.symm ▸ hrle)
          · exact ⟨1, fun ⟨h, _⟩ ↦ hjc h⟩
      let V : J → Set (WithScott JohnstoneDcpo) := fun j ↦ (C_except j.1)ᶜ
      obtain ⟨j₀, hj₀J⟩ := hJne
      classical
      have hVcov : K ⊆ ⋃ j : J, V j := fun x _ ↦ mem_iUnion.mpr <|
        if hxj : (ofScott x).fst ∈ J then ⟨⟨(ofScott x).fst, hxj⟩, fun ⟨_, hne, _⟩ ↦ hne rfl⟩
        else ⟨⟨j₀, hj₀J⟩, fun ⟨hxj', _⟩ ↦ hxj hxj'⟩
      obtain ⟨t, ht⟩ :=
        hKcs.isCompact.elim_finite_subcover V (fun j ↦ (hC_closed j.1).isOpen_compl) hVcov
      have hJsub : ∀ j : J, j ∈ t := fun j ↦ by
        obtain ⟨j', hj't, hpV⟩ := mem_iUnion₂.mp (ht (hkMin_mem j))
        have heq : j.1 = j'.1 := by_contra fun hne ↦ hpV ⟨j.2, hne, kMin j, rfl, le_rfl⟩
        exact (Subtype.ext heq : j = j') ▸ hj't
      have hJfin : J.Finite := by
        have : Finite J := Finite.of_injective
          (fun j : J ↦ (⟨j, hJsub j⟩ : {j : J // j ∈ t})) fun _ _ h ↦ congrArg Subtype.val h
        exact Set.toFinite J
      let m₀ : ℕ+ := kMin ⟨j₀, hj₀J⟩
      let M_small : Set ℕ+ := {n ∈ Set.Icc 1 m₀ | jPt n ⊤ ∈ K}
      have hM_fin : M_small.Finite := (Set.finite_Icc 1 m₀).subset fun _ h ↦ h.1
      have hF_col_fin : (Set.range fun j : J ↦ jPt j.1 (kMin j : WithTop ℕ+)).Finite := by
        have : Finite J := hJfin.to_subtype; exact Set.finite_range _
      let F_set : Set (WithScott JohnstoneDcpo) :=
        (Set.range fun j : J ↦ jPt j.1 (kMin j : WithTop ℕ+)) ∪
          (fun n : ℕ+ ↦ jPt n ⊤) '' M_small
      have hF_fin : F_set.Finite := hF_col_fin.union (hM_fin.image _)
      let F : Finset (WithScott JohnstoneDcpo) := hF_fin.toFinset
      have hFne : F.Nonempty :=
        ⟨jPt j₀ (m₀ : WithTop ℕ+), hF_fin.mem_toFinset.mpr (Or.inl ⟨⟨j₀, hj₀J⟩, rfl⟩)⟩
      refine ⟨F, hFne, Subset.antisymm (fun x hxK ↦ ?_) (upperClosure_min ?_ hKup)⟩
      · rw [SetLike.mem_coe, mem_upperClosure]
        rcases johnstone_withScott_cases x with ⟨hxeq, _⟩ | ⟨k, hxeq, _⟩
        · let n := (ofScott x).fst
          by_cases hnm : m₀ ≤ n
          · exact ⟨jPt j₀ (m₀ : WithTop ℕ+), hF_fin.mem_toFinset.mpr (Or.inl ⟨⟨j₀, hj₀J⟩, rfl⟩),
              hxeq.symm ▸ Or.inr ⟨rfl, WithTop.coe_le_coe.mpr hnm⟩⟩
          · exact ⟨jPt n ⊤, hF_fin.mem_toFinset.mpr
              (Or.inr ⟨n, ⟨⟨n.2, le_of_not_ge hnm⟩, hxeq ▸ hxK⟩, rfl⟩), hxeq.ge⟩
        · let j := (ofScott x).fst
          have hjJ : j ∈ J := ⟨k, hxeq ▸ hxK⟩
          exact ⟨jPt j (kMin ⟨j, hjJ⟩ : WithTop ℕ+),
            hF_fin.mem_toFinset.mpr (Or.inl ⟨⟨j, hjJ⟩, rfl⟩),
            hxeq.symm ▸ Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (hkMin_le ⟨j, hjJ⟩ k (hxeq ▸ hxK))⟩⟩
      · intro x hxF
        rcases hF_fin.mem_toFinset.mp hxF with ⟨j, rfl⟩ | ⟨n, ⟨_, hnK⟩, rfl⟩
        · exact hkMin_mem j
        · exact hnK
  · rintro (⟨hKne, hKsub⟩ | ⟨F, hFne, rfl⟩)
    · refine ⟨hKne, isCompact_of_finite_subcover fun U hUopen hUcov ↦ ?_, ?_⟩
      · obtain ⟨x₀, hx₀K⟩ := hKne
        obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hUcov hx₀K)
        obtain ⟨m, hm⟩ := exists_tail_johnstoneMax_subset_of_isOpen (hUopen i₀) ⟨x₀, hxi₀⟩
        have hrem_fin : (K \ U i₀).Finite :=
          ((Set.finite_Icc (1 : ℕ+) m).image (fun n : ℕ+ ↦ jPt n ⊤)).subset fun z ⟨hzK, hznU⟩ ↦ by
            have hzeq : jPt (ofScott z).fst ⊤ = z :=
              WithScott.ofScott_inj.mp (JohnstoneDcpo.ext rfl (hKsub hzK).symm)
            exact ⟨(ofScott z).fst, ⟨(ofScott z).fst.2,
              le_of_not_gt fun hlt ↦ hznU (hzeq ▸ hm (ofScott z).fst hlt.le)⟩, hzeq⟩
        obtain ⟨t, ht⟩ :=
          hrem_fin.isCompact.elim_finite_subcover U hUopen (Set.sdiff_subset.trans hUcov)
        classical
        refine ⟨insert i₀ t, fun z hzK ↦ ?_⟩
        by_cases hzi₀ : z ∈ U i₀
        · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hzi₀⟩
        · obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.mp (ht ⟨hzK, hzi₀⟩)
          exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hzi⟩
      · rw [stableUnderGeneralization_iff_isUpperSet_of_closure_eq_Iic
          (fun _ ↦ Topology.IsScott.closure_singleton)]
        intro x y hxy hxK
        have heq : y = x :=
          WithScott.ofScott_inj.mp (le_antisymm ((mem_johnstoneMax_iff_isMax.mp (hKsub hxK)) hxy)
            hxy)
        exact heq ▸ hxK
    · exact upperClosure_finset_mem_nonemptyCompactSaturateds_withScott hFne

/-- The Scott space $\Sigma \mathbb{J}$ is not well-filtered. -/
theorem not_isWellFilteredSpace_withScott_johnstoneDcpo :
    ¬ IsWellFilteredSpace (WithScott JohnstoneDcpo) := by
  intro hWF
  let tailSet (m : ℕ+) : Set (WithScott JohnstoneDcpo) := {x | ∃ n : ℕ+, m ≤ n ∧ x = jPt n ⊤}
  let ℱ : Set (Set (WithScott JohnstoneDcpo)) := Set.range tailSet
  have hℱfilt : IsFilteredFamily ℱ := by
    refine ⟨⟨tailSet 1, 1, rfl⟩, ?_⟩
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
    exact ⟨tailSet (max m₁ m₂), ⟨max m₁ m₂, rfl⟩,
      fun _ ⟨n, hmn, h⟩ ↦ ⟨n, (le_max_left m₁ m₂).trans hmn, h⟩,
      fun _ ⟨n, hmn, h⟩ ↦ ⟨n, (le_max_right m₁ m₂).trans hmn, h⟩⟩
  have hℱcs : ∀ K ∈ ℱ, IsCompactSaturated K := by
    rintro _ ⟨m, rfl⟩
    have hmem : tailSet m ∈ nonemptyCompactSaturateds (WithScott JohnstoneDcpo) := by
      rw [nonemptyCompactSaturateds_withScott_johnstoneDcpo]
      exact Or.inl ⟨⟨jPt m ⊤, m, le_rfl, rfl⟩, fun _ ⟨_, _, h⟩ ↦ h ▸ rfl⟩
    exact hmem.2
  have hsInter : ⋂₀ ℱ ⊆ (∅ : Set (WithScott JohnstoneDcpo)) := fun x hx ↦ by
    obtain ⟨n, _, rfl⟩ := hx (tailSet 1) ⟨1, rfl⟩
    obtain ⟨n', hn', heq⟩ := hx (tailSet (n + 1)) ⟨n + 1, rfl⟩
    have hnn' : n = n' := congrArg JohnstoneDcpo.fst (WithScott.toScott_inj.mp heq)
    exact ((PNat.lt_add_one_iff.mpr le_rfl).not_ge (hnn' ▸ hn')).elim
  obtain ⟨_, ⟨m, rfl⟩, hm_empty⟩ :=
    hWF.exists_subset_of_sInter_subset hℱfilt hℱcs isOpen_empty hsInter
  exact hm_empty ⟨m, le_rfl, rfl⟩

/-! ### 3. Johnstone's DCPO with Top and Its Scott Space $\Sigma \mathbb{J}_\top$ -/

private abbrev coeScottToWithTop (x : WithScott JohnstoneDcpo) : WithTop JohnstoneDcpo :=
  ((ofScott x : JohnstoneDcpo) : WithTop JohnstoneDcpo)

private abbrev coeWithScottJohnstone (x : WithScott JohnstoneDcpo) :
    WithScott (WithTop JohnstoneDcpo) :=
  toScott (coeScottToWithTop x)

private lemma coeScottToWithTop_injective : Function.Injective coeScottToWithTop :=
  WithTop.coe_injective.comp ofScott.injective

private lemma coeWithScottJohnstone_injective : Function.Injective coeWithScottJohnstone :=
  toScott.injective.comp coeScottToWithTop_injective

private lemma withTop_withScott_cases (z : WithScott (WithTop JohnstoneDcpo)) :
    z = toScott ⊤ ∨ ∃ x : WithScott JohnstoneDcpo, z = coeWithScottJohnstone x := by
  rcases eq_or_ne (ofScott z) ⊤ with htop | hne
  · exact Or.inl (WithScott.ofScott_inj.mp htop)
  · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
    exact Or.inr ⟨toScott x, WithScott.ofScott_inj.mp hx.symm⟩

private lemma exists_isLUB_coe_of_notMem_top {D : Set (WithTop JohnstoneDcpo)} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) (htop : (⊤ : WithTop JohnstoneDcpo) ∉ D) :
    ∃ u : JohnstoneDcpo, IsLUB (((↑) : JohnstoneDcpo → WithTop JohnstoneDcpo) ⁻¹' D) u ∧
      IsLUB D (u : WithTop JohnstoneDcpo) := by
  let D₀ : Set JohnstoneDcpo := ((↑) : JohnstoneDcpo → WithTop JohnstoneDcpo) ⁻¹' D
  obtain ⟨z₀, hz₀D⟩ := hDne
  obtain ⟨x₀, rfl⟩ := WithTop.ne_top_iff_exists.mp (fun h : z₀ = ⊤ ↦ htop (h ▸ hz₀D))
  have hD₀dir : DirectedOn (· ≤ ·) D₀ := fun x hx y hy ↦ by
    obtain ⟨z, hzD, hxz, hyz⟩ := hDdir x hx y hy
    obtain ⟨w, rfl⟩ := WithTop.ne_top_iff_exists.mp (fun h : z = ⊤ ↦ htop (h ▸ hzD))
    exact ⟨w, hzD, WithTop.coe_le_coe.mp hxz, WithTop.coe_le_coe.mp hyz⟩
  obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB ⟨x₀, hz₀D⟩ hD₀dir
  refine ⟨u, hu, ⟨fun z hzD ↦ ?_, fun b hb ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.mp (fun h : z = ⊤ ↦ htop (h ▸ hzD))
    exact WithTop.coe_le_coe.mpr (hu.1 hzD)
  · rcases eq_or_ne b ⊤ with rfl | hbne
    · exact le_top
    · obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.mp hbne
      exact WithTop.coe_le_coe.mpr (hu.2 fun _ hx ↦ WithTop.coe_le_coe.mp (hb hx))

/-- Adding a top element $\top$ to `JohnstoneDcpo` yields a dcpo `WithTop JohnstoneDcpo`. -/
instance instIsDirectedCompleteWithTopJohnstoneDcpo :
    Order.IsDirectedComplete (WithTop JohnstoneDcpo) where
  exists_isLUB D hDne hDdir := by
    by_cases htop : (⊤ : WithTop JohnstoneDcpo) ∈ D
    · exact ⟨⊤, ⟨fun _ _ ↦ le_top, fun _ hb ↦ hb htop⟩⟩
    · obtain ⟨u, _, hu⟩ := exists_isLUB_coe_of_notMem_top hDne hDdir htop; exact ⟨u, hu⟩

/-- The singleton `{⊤}` is Scott-open in `WithTop JohnstoneDcpo`. -/
theorem isOpen_singleton_top_scott :
    @IsOpen (WithTop JohnstoneDcpo) (Topology.scott (WithTop JohnstoneDcpo) Set.univ) {⊤} := by
  let tS : TopologicalSpace (WithTop JohnstoneDcpo) :=
    Topology.scott (WithTop JohnstoneDcpo) Set.univ
  have hIsScott : @Topology.IsScott (WithTop JohnstoneDcpo) Set.univ _ tS := ⟨rfl⟩
  change @IsOpen (WithTop JohnstoneDcpo) tS {⊤}
  rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (WithTop JohnstoneDcpo) Set.univ _ tS _ hIsScott, dirSupInaccOn_univ]
  refine ⟨fun _ _ hxy hx ↦ top_unique ((mem_singleton_iff.mp hx) ▸ hxy),
    fun D hDne hDdir a halub ha ↦ ?_⟩
  obtain rfl := mem_singleton_iff.mp ha
  by_cases htop : (⊤ : WithTop JohnstoneDcpo) ∈ D
  · exact ⟨⊤, htop, rfl⟩
  · obtain ⟨u, _, hu⟩ := exists_isLUB_coe_of_notMem_top hDne hDdir htop
    exact False.elim (WithTop.coe_ne_top (hu.unique halub))

/-- The singleton `{toScott ⊤}` is open in `Topology.WithScott (WithTop JohnstoneDcpo)`. -/
theorem isOpen_singleton_top_withScott :
    IsOpen ({toScott (⊤ : WithTop JohnstoneDcpo)} : Set (WithScott (WithTop JohnstoneDcpo))) :=
  isOpen_singleton_top_scott

private lemma isOpen_scott_withTop_iff {W : Set (WithTop JohnstoneDcpo)} :
    @IsOpen (WithTop JohnstoneDcpo) (Topology.scott (WithTop JohnstoneDcpo) Set.univ) W ↔
      W = ∅ ∨ W = {⊤} ∨ ∃ U : Set (WithScott JohnstoneDcpo),
        IsOpen U ∧ U.Nonempty ∧ W = coeScottToWithTop '' U ∪ {⊤} := by
  let tS : TopologicalSpace (WithTop JohnstoneDcpo) :=
    Topology.scott (WithTop JohnstoneDcpo) Set.univ
  have hIsScott : @Topology.IsScott (WithTop JohnstoneDcpo) Set.univ _ tS := ⟨rfl⟩
  constructor
  · intro hW
    change @IsOpen (WithTop JohnstoneDcpo) tS W at hW
    rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (WithTop JohnstoneDcpo) Set.univ _ tS _ hIsScott, dirSupInaccOn_univ] at hW
    obtain ⟨hWup, hWinacc⟩ := hW
    rcases W.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀W⟩
    · exact Or.inl rfl
    · have htopW : (⊤ : WithTop JohnstoneDcpo) ∈ W := hWup le_top hz₀W
      let U : Set (WithScott JohnstoneDcpo) := coeScottToWithTop ⁻¹' W
      rcases U.eq_empty_or_nonempty with hUempty | hUne
      · refine Or.inr (Or.inl (Subset.antisymm (fun z hzW ↦ ?_) (singleton_subset_iff.mpr htopW)))
        rcases eq_or_ne z ⊤ with rfl | hzne
        · exact rfl
        · obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.mp hzne
          have hxU : toScott x ∈ U := hzW
          rw [hUempty] at hxU; exact hxU.elim
      · have hUopen : IsOpen U := by
          rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ),
            dirSupInaccOn_univ]
          refine ⟨fun _ _ hxy hxU ↦ hWup (WithTop.coe_le_coe.mpr hxy) hxU,
            fun d hdne hddir a halub haU ↦ ?_⟩
          have hd'dir : DirectedOn (· ≤ ·) (coeScottToWithTop '' d) := by
            rintro _ ⟨x, hxd, rfl⟩ _ ⟨y, hyd, rfl⟩
            obtain ⟨z, hzd, hxz, hyz⟩ := hddir x hxd y hyd
            exact ⟨_, ⟨z, hzd, rfl⟩, WithTop.coe_le_coe.mpr hxz, WithTop.coe_le_coe.mpr hyz⟩
          have hd'lub : IsLUB (coeScottToWithTop '' d) (coeScottToWithTop a) := by
            refine ⟨by rintro _ ⟨x, hxd, rfl⟩; exact WithTop.coe_le_coe.mpr (halub.1 hxd),
              fun b hb ↦ ?_⟩
            rcases eq_or_ne b ⊤ with rfl | hbne
            · exact le_top
            · obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.mp hbne
              exact WithTop.coe_le_coe.mpr (halub.2 fun x hxd ↦
                WithTop.coe_le_coe.mp (hb ⟨x, hxd, rfl⟩))
          obtain ⟨_, ⟨x, hxd, rfl⟩, hxW⟩ := hWinacc (hdne.image _) hd'dir hd'lub haU
          exact ⟨x, hxd, hxW⟩
        refine Or.inr (Or.inr ⟨U, hUopen, hUne, Subset.antisymm (fun z hzW ↦ ?_) ?_⟩)
        · rcases eq_or_ne z ⊤ with rfl | hzne
          · exact Or.inr rfl
          · obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.mp hzne
            exact Or.inl ⟨toScott x, hzW, rfl⟩
        · rintro z (⟨_, hxU, rfl⟩ | rfl); exacts [hxU, htopW]
  · rintro (rfl | rfl | ⟨U, hUopen, _, rfl⟩)
    · exact @isOpen_empty _ tS
    · exact isOpen_singleton_top_scott
    · change @IsOpen (WithTop JohnstoneDcpo) tS (coeScottToWithTop '' U ∪ {⊤})
      rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (WithTop JohnstoneDcpo) Set.univ _ tS _ hIsScott, dirSupInaccOn_univ]
      obtain ⟨hUup, hUinacc⟩ :=
        (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hUopen
      rw [dirSupInaccOn_univ] at hUinacc
      refine ⟨fun z w hzw hz ↦ ?_, fun D hDne hDdir a halub ha ↦ ?_⟩
      · rcases eq_or_ne w ⊤ with rfl | hwne
        · exact Or.inr rfl
        · obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp hwne
          rcases hz with ⟨x, hxU, rfl⟩ | rfl
          · exact Or.inl ⟨toScott y, hUup (WithTop.coe_le_coe.mp hzw) hxU, rfl⟩
          · exact False.elim (WithTop.coe_ne_top (top_unique hzw))
      · by_cases htopD : (⊤ : WithTop JohnstoneDcpo) ∈ D
        · exact ⟨⊤, htopD, Or.inr rfl⟩
        · obtain ⟨u, hu₀, hu⟩ := exists_isLUB_coe_of_notMem_top hDne hDdir htopD
          obtain rfl := halub.unique hu
          rcases ha with ⟨x, hxU, hxeq⟩ | hbad
          · have huU : toScott u ∈ U := by
              have hux : toScott u = x := WithScott.ofScott_inj.mp (WithTop.coe_injective hxeq.symm)
              rwa [hux]
            obtain ⟨z₀, hz₀D⟩ := hDne
            obtain ⟨w₀, rfl⟩ := WithTop.ne_top_iff_exists.mp (fun h : z₀ = ⊤ ↦ htopD (h ▸ hz₀D))
            have hddir : DirectedOn (· ≤ ·) (coeScottToWithTop ⁻¹' D) := fun w₁ hw₁ w₂ hw₂ ↦ by
              obtain ⟨z, hzD, hw₁z, hw₂z⟩ :=
                hDdir (coeScottToWithTop w₁) hw₁ (coeScottToWithTop w₂) hw₂
              obtain ⟨w, rfl⟩ := WithTop.ne_top_iff_exists.mp (fun h : z = ⊤ ↦ htopD (h ▸ hzD))
              exact ⟨toScott w, hzD, WithTop.coe_le_coe.mp hw₁z, WithTop.coe_le_coe.mp hw₂z⟩
            obtain ⟨w, hwd, hwU⟩ := hUinacc ⟨toScott w₀, hz₀D⟩ hddir hu₀ huU
            exact ⟨coeScottToWithTop w, hwd, Or.inl ⟨w, hwU, rfl⟩⟩
          · exact False.elim (WithTop.coe_ne_top hbad)

private lemma preimage_coeScottToWithTop_image_union_top (U : Set (WithScott JohnstoneDcpo)) :
    coeScottToWithTop ⁻¹' (coeScottToWithTop '' U ∪ {⊤}) = U := by
  ext x; simp only [mem_preimage, mem_union, mem_image, mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hyU, hyx⟩ ↦ (coeScottToWithTop_injective hyx) ▸ hyU)
    fun hbad ↦ False.elim (WithTop.coe_ne_top hbad), fun hxU ↦ Or.inl ⟨x, hxU, rfl⟩⟩

/-- The canonical inclusion $\Sigma \mathbb{J} \hookrightarrow \Sigma \mathbb{J}_\top$ is a closed
topological embedding whose image is $\mathbb{J}_\top \setminus \{\top\}$. -/
theorem isClosedEmbedding_coe_withScott_johnstoneDcpo :
    IsClosedEmbedding (fun x : WithScott JohnstoneDcpo ↦
      toScott ((ofScott x : JohnstoneDcpo) : WithTop JohnstoneDcpo)) := by
  change IsClosedEmbedding coeWithScottJohnstone
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ coeWithScottJohnstone_injective ?_
  · refine continuous_def.mpr fun W hW ↦ ?_
    have hW' : @IsOpen (WithTop JohnstoneDcpo) (Topology.scott (WithTop JohnstoneDcpo) Set.univ)
        (toScott ⁻¹' W) := hW
    rcases isOpen_scott_withTop_iff.mp hW' with h0 | htop | ⟨U, hUopen, _, hUeq⟩
    · have hpre : coeScottToWithTop ⁻¹' (toScott ⁻¹' W) = ∅ := by simp [h0]
      exact hpre ▸ isOpen_empty
    · have hpre : coeWithScottJohnstone ⁻¹' W = ∅ := by
        ext x; change coeScottToWithTop x ∈ toScott ⁻¹' W ↔ False
        rw [htop]; exact ⟨WithTop.coe_ne_top, False.elim⟩
      exact hpre ▸ isOpen_empty
    · have hpre : coeScottToWithTop ⁻¹' (toScott ⁻¹' W) = U := by
        rw [hUeq, preimage_coeScottToWithTop_image_union_top]
      exact hpre ▸ hUopen
  · intro F hF
    rw [← isOpen_compl_iff]
    have hcompl : toScott ⁻¹' (coeWithScottJohnstone '' F)ᶜ = coeScottToWithTop '' Fᶜ ∪ {⊤} := by
      ext z
      rcases eq_or_ne z ⊤ with rfl | hzne
      · simp [coeWithScottJohnstone, coeScottToWithTop]
      · obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.mp hzne
        change ¬ (∃ y ∈ F, coeWithScottJohnstone y = coeWithScottJohnstone (toScott x)) ↔
          coeScottToWithTop (toScott x) ∈ coeScottToWithTop '' Fᶜ ∪ {⊤}
        simp only [coeWithScottJohnstone_injective.eq_iff, exists_eq_right, mem_union, mem_image,
          coeScottToWithTop_injective.eq_iff, mem_singleton_iff, WithTop.coe_ne_top, or_false,
          mem_compl_iff]
    change @IsOpen (WithTop JohnstoneDcpo) (Topology.scott (WithTop JohnstoneDcpo) Set.univ)
      (toScott ⁻¹' (coeWithScottJohnstone '' F)ᶜ)
    rw [hcompl, isOpen_scott_withTop_iff]
    rcases Fᶜ.eq_empty_or_nonempty with hU0 | hUne
    · rw [hU0]; simp
    · exact Or.inr (Or.inr ⟨Fᶜ, hF.isOpen_compl, hUne, rfl⟩)

/-- The irreducible closed subsets of $\Sigma \mathbb{J}_\top$ are precisely the point closures
$\overline{\{x\}} = \downarrow_{\mathbb{J}_\top} x$ ($x \in \mathbb{J}_\top$) together with
$\mathbb{J}$ itself. -/
theorem irreducibleCloseds_withScott_withTop_johnstoneDcpo :
    irreducibleCloseds (WithScott (WithTop JohnstoneDcpo)) =
      (Set.range fun x : WithScott (WithTop JohnstoneDcpo) ↦ Set.Iic x) ∪
        {Set.range fun x : JohnstoneDcpo ↦ toScott (x : WithTop JohnstoneDcpo)} := by
  have hemb : IsClosedEmbedding coeWithScottJohnstone :=
    isClosedEmbedding_coe_withScott_johnstoneDcpo
  have hrange_eq : (Set.range fun x : JohnstoneDcpo ↦ toScott (x : WithTop JohnstoneDcpo)) =
      Set.range coeWithScottJohnstone := by
    ext z; simp only [mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨toScott x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨ofScott x, hx⟩⟩
  ext F
  simp only [mem_irreducibleCloseds_iff, mem_union, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨hFcl, hFirr⟩
    have hFlow : IsLowerSet F := Topology.IsScott.isLowerSet_of_isClosed hFcl
    by_cases htop : toScott (⊤ : WithTop JohnstoneDcpo) ∈ F
    · refine Or.inl ⟨toScott (⊤ : WithTop JohnstoneDcpo), Subset.antisymm ?_ ?_⟩
      · intro z _; exact hFlow (le_top : ofScott z ≤ ⊤) htop
      · intro z _; exact (le_top : ofScott z ≤ ⊤)
    · have hFsub : F ⊆ Set.range coeWithScottJohnstone := fun z hzF ↦ by
        rcases withTop_withScott_cases z with rfl | ⟨x, rfl⟩
        · exact False.elim (htop hzF)
        · exact ⟨x, rfl⟩
      let F₀ : Set (WithScott JohnstoneDcpo) := coeWithScottJohnstone ⁻¹' F
      have hFimg : coeWithScottJohnstone '' F₀ = F := image_preimage_eq_of_subset hFsub
      obtain ⟨z₀, hz₀F⟩ := hFirr.nonempty
      obtain ⟨x₀, rfl⟩ := hFsub hz₀F
      have hF₀irr : IsIrreducible F₀ := by
        refine ⟨⟨x₀, hz₀F⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr fun A B hA hB hAB ↦ ?_⟩
        have hcov : F ⊆ coeWithScottJohnstone '' A ∪ coeWithScottJohnstone '' B := by
          rw [← image_union, ← hFimg]; exact image_mono hAB
        rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFirr.isPreirreducible
            (coeWithScottJohnstone '' A) (coeWithScottJohnstone '' B)
            (hemb.isClosedMap A hA) (hemb.isClosedMap B hB) hcov with hFA | hFB
        · exact Or.inl ((image_subset_image_iff hemb.injective).mp (hFimg ▸ hFA))
        · exact Or.inr ((image_subset_image_iff hemb.injective).mp (hFimg ▸ hFB))
      have hF₀mem : F₀ ∈ irreducibleCloseds (WithScott JohnstoneDcpo) :=
        ⟨hFcl.preimage hemb.continuous, hF₀irr⟩
      rw [irreducibleCloseds_withScott_johnstoneDcpo] at hF₀mem
      rcases hF₀mem with ⟨y, hF₀y⟩ | hF₀univ
      · refine Or.inl ⟨coeWithScottJohnstone y, ?_⟩
        rw [← hFimg, ← hF₀y]; ext z
        rcases withTop_withScott_cases z with rfl | ⟨w, rfl⟩
        · simp only [mem_Iic, mem_image]
          refine ⟨fun hbad ↦ ?_, fun ⟨_, _, hbad⟩ ↦
            False.elim (WithTop.coe_ne_top (WithScott.toScott_inj.mp hbad))⟩
          have hbad' : (⊤ : WithTop JohnstoneDcpo) ≤ coeScottToWithTop y := hbad
          exact False.elim (WithTop.coe_ne_top (top_unique hbad'))
        · simp only [mem_Iic, mem_image, coeWithScottJohnstone_injective.eq_iff, exists_eq_right]
          exact WithTop.coe_le_coe
      · exact Or.inr (by rw [hrange_eq, ← hFimg, hF₀univ, image_univ])
  · rintro (⟨x, rfl⟩ | rfl)
    · rw [← Topology.IsScott.closure_singleton]; exact closure_singleton_mem_irreducibleCloseds x
    · rw [hrange_eq, ← image_univ]
      have huniv : (Set.univ : Set (WithScott JohnstoneDcpo)) ∈
          irreducibleCloseds (WithScott JohnstoneDcpo) := by
        rw [irreducibleCloseds_withScott_johnstoneDcpo]; exact Or.inr rfl
      exact ⟨hemb.isClosedMap Set.univ isClosed_univ,
        huniv.2.image coeWithScottJohnstone hemb.continuous.continuousOn⟩

/-- The Scott space $\Sigma \mathbb{J}_\top$ is not quasi-sober, as $\mathbb{J} \subseteq
\mathbb{J}_\top$ is irreducible and Scott-closed with no generic point. -/
theorem not_quasiSober_withScott_withTop_johnstoneDcpo :
    ¬ QuasiSober (WithScott (WithTop JohnstoneDcpo)) := by
  intro hQS
  let J_sub : Set (WithScott (WithTop JohnstoneDcpo)) :=
    Set.range fun x : JohnstoneDcpo ↦ toScott (x : WithTop JohnstoneDcpo)
  have hmem : J_sub ∈ irreducibleCloseds (WithScott (WithTop JohnstoneDcpo)) := by
    rw [irreducibleCloseds_withScott_withTop_johnstoneDcpo]; exact Or.inr rfl
  obtain ⟨z, hz⟩ := @QuasiSober.sober _ _ hQS J_sub hmem.2 hmem.1
  rw [IsGenericPoint, Topology.IsScott.closure_singleton] at hz
  rcases withTop_withScott_cases z with rfl | ⟨x, rfl⟩
  · obtain ⟨y, hy⟩ : toScott (⊤ : WithTop JohnstoneDcpo) ∈ J_sub := by
      rw [← hz]; exact mem_Iic.mpr le_rfl
    exact WithTop.coe_ne_top (WithScott.toScott_inj.mp hy)
  · let n : ℕ+ := (ofScott x).fst + 1
    have hn_mem : coeWithScottJohnstone (jPt n ⊤) ∈ Set.Iic (coeWithScottJohnstone x) := by
      rw [hz]; exact ⟨⟨n, ⊤⟩, rfl⟩
    have hle : (⟨n, ⊤⟩ : JohnstoneDcpo) ≤ ofScott x := WithTop.coe_le_coe.mp hn_mem
    exact (PNat.lt_add_one_iff.mpr le_rfl).ne'
      (congrArg JohnstoneDcpo.fst (johnstone_eq_of_snd_eq_top_of_le rfl hle))

/-- The nonempty compact saturated subsets of $\Sigma \mathbb{J}_\top$ are precisely the upper
closures $\uparrow_{\mathbb{J}_\top} G$ of nonempty subsets $G \subseteq \mathbb{J}_{\max} \cup
\{\top\}$ together with the upper closures $\uparrow_{\mathbb{J}_\top} F$ of nonempty finite subsets
$F \subseteq \mathbb{J}_\top$. -/
theorem nonemptyCompactSaturateds_withScott_withTop_johnstoneDcpo :
    nonemptyCompactSaturateds (WithScott (WithTop JohnstoneDcpo)) =
      {K | ∃ G : Set (WithScott (WithTop JohnstoneDcpo)), G.Nonempty ∧
        G ⊆ {z | z = toScott ⊤ ∨ ∃ x ∈ johnstoneMax, z = toScott (x : WithTop JohnstoneDcpo)} ∧
        K = (upperClosure G : Set (WithScott (WithTop JohnstoneDcpo)))} ∪
      {K | ∃ F : Finset (WithScott (WithTop JohnstoneDcpo)), F.Nonempty ∧
        K = (upperClosure (F : Set (WithScott (WithTop JohnstoneDcpo))) :
          Set (WithScott (WithTop JohnstoneDcpo)))} := by
  have hemb : IsClosedEmbedding coeWithScottJohnstone :=
    isClosedEmbedding_coe_withScott_johnstoneDcpo
  let topPt : WithScott (WithTop JohnstoneDcpo) := toScott ⊤
  ext K; simp only [mem_nonemptyCompactSaturateds_iff, mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hKne, hKcs⟩
    have hKup : IsUpperSet K :=
      (stableUnderGeneralization_iff_isUpperSet_of_closure_eq_Iic
        (fun _ ↦ Topology.IsScott.closure_singleton)).mp hKcs.stableUnderGeneralization
    obtain ⟨z₀, hz₀K⟩ := hKne
    have htopK : topPt ∈ K := hKup (le_top : ofScott z₀ ≤ ⊤) hz₀K
    let K₀ : Set (WithScott JohnstoneDcpo) := coeWithScottJohnstone ⁻¹' K
    rcases K₀.eq_empty_or_nonempty with hK₀empty | hK₀ne
    · refine Or.inr ⟨{topPt}, Finset.singleton_nonempty topPt, Subset.antisymm (fun z hzK ↦ ?_) ?_⟩
      · rw [Finset.coe_singleton, upperClosure_singleton, UpperSet.coe_Ici, mem_Ici]
        rcases withTop_withScott_cases z with rfl | ⟨x, rfl⟩
        · exact le_rfl
        · have hxK₀ : x ∈ K₀ := hzK; rw [hK₀empty] at hxK₀; exact hxK₀.elim
      · rw [Finset.coe_singleton, upperClosure_singleton, UpperSet.coe_Ici]
        exact hKup.Ici_subset htopK
    · have hK₀sat : StableUnderGeneralization K₀ :=
        (stableUnderGeneralization_iff_isUpperSet_of_closure_eq_Iic
          (fun _ ↦ Topology.IsScott.closure_singleton)).mpr
          fun _ _ hxy hxK₀ ↦ hKup (WithTop.coe_le_coe.mpr hxy) hxK₀
      have hK₀mem : K₀ ∈ nonemptyCompactSaturateds (WithScott JohnstoneDcpo) :=
        ⟨hK₀ne, hemb.isCompact_preimage hKcs.isCompact, hK₀sat⟩
      rw [nonemptyCompactSaturateds_withScott_johnstoneDcpo] at hK₀mem
      rcases hK₀mem with ⟨_, hK₀max⟩ | ⟨F₀, hF₀ne, hK₀eq⟩
      · refine Or.inl ⟨coeWithScottJohnstone '' K₀, hK₀ne.image _, ?_,
          Subset.antisymm (fun z hzK ↦ ?_) (upperClosure_min ?_ hKup)⟩
        · rintro _ ⟨x, hxK₀, rfl⟩; exact Or.inr ⟨ofScott x, hK₀max hxK₀, rfl⟩
        · rw [SetLike.mem_coe, mem_upperClosure]
          rcases withTop_withScott_cases z with rfl | ⟨x, rfl⟩
          · obtain ⟨x₀, hx₀K₀⟩ := hK₀ne
            exact ⟨coeWithScottJohnstone x₀, ⟨x₀, hx₀K₀, rfl⟩, (le_top : coeScottToWithTop x₀ ≤ ⊤)⟩
          · exact ⟨coeWithScottJohnstone x, ⟨x, hzK, rfl⟩, le_rfl⟩
        · rintro _ ⟨x, hx, rfl⟩; exact hx
      · right; classical
        refine ⟨F₀.image coeWithScottJohnstone, hF₀ne.image _,
          Subset.antisymm (fun z hzK ↦ ?_) (upperClosure_min ?_ hKup)⟩
        · rw [SetLike.mem_coe, mem_upperClosure]
          rcases withTop_withScott_cases z with rfl | ⟨x, rfl⟩
          · obtain ⟨x₀, hx₀F₀⟩ := hF₀ne
            exact ⟨coeWithScottJohnstone x₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx₀F₀),
              (le_top : coeScottToWithTop x₀ ≤ ⊤)⟩
          · have hxK₀ : x ∈ K₀ := hzK
            rw [hK₀eq, SetLike.mem_coe, mem_upperClosure] at hxK₀
            obtain ⟨y, hyF₀, hyx⟩ := hxK₀
            exact ⟨coeWithScottJohnstone y, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyF₀),
              WithTop.coe_le_coe.mpr hyx⟩
        · intro z hzF
          obtain ⟨y, hyF₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzF)
          exact show y ∈ K₀ from hK₀eq ▸ subset_upperClosure hyF₀
  · rintro (⟨G, hGne, hGsub, rfl⟩ | ⟨F, hFne, rfl⟩)
    · refine ⟨hGne.mono subset_upperClosure, ?_,
        (stableUnderGeneralization_iff_isUpperSet_of_closure_eq_Iic
          (fun _ ↦ Topology.IsScott.closure_singleton)).mpr (upperClosure G).upper⟩
      let G₀ : Set (WithScott JohnstoneDcpo) := coeWithScottJohnstone ⁻¹' G
      rcases G₀.eq_empty_or_nonempty with hG₀empty | hG₀ne
      · have hGeq : (upperClosure G : Set (WithScott (WithTop JohnstoneDcpo))) = {topPt} := by
          refine Subset.antisymm (fun z hz ↦ ?_) ?_
          · obtain ⟨w, hwG, hwz⟩ := mem_upperClosure.mp hz
            rcases hGsub hwG with rfl | ⟨x, _, rfl⟩
            · exact mem_singleton_iff.mpr
                (WithScott.ofScott_inj.mp (top_unique (hwz : (⊤ : WithTop _) ≤ _)))
            · have hxG₀ : toScott x ∈ G₀ := hwG; rw [hG₀empty] at hxG₀; exact hxG₀.elim
          · obtain ⟨w, hwG⟩ := hGne
            exact singleton_subset_iff.mpr ⟨w, hwG, (le_top : ofScott w ≤ ⊤)⟩
        exact hGeq ▸ isCompact_singleton
      · have hG₀max : G₀ ⊆ ofScott ⁻¹' johnstoneMax := fun x hxG₀ ↦ by
          rcases hGsub hxG₀ with hbad | ⟨y, hyMax, hy⟩
          · exact False.elim (WithTop.coe_ne_top (WithScott.toScott_inj.mp hbad))
          · have hxy : ofScott x = y := WithTop.coe_injective (WithScott.toScott_inj.mp hy)
            change ofScott x ∈ johnstoneMax; rwa [hxy]
        have hG₀mem : G₀ ∈ nonemptyCompactSaturateds (WithScott JohnstoneDcpo) := by
          rw [nonemptyCompactSaturateds_withScott_johnstoneDcpo]
          exact Or.inl ⟨hG₀ne, hG₀max⟩
        have hKeq : (upperClosure G : Set (WithScott (WithTop JohnstoneDcpo))) =
            coeWithScottJohnstone '' G₀ ∪ {topPt} := by
          ext z; rcases withTop_withScott_cases z with rfl | ⟨y, rfl⟩
          · rw [SetLike.mem_coe, mem_upperClosure, mem_union, mem_singleton_iff]
            obtain ⟨x₀, hx₀⟩ := hG₀ne
            exact ⟨fun _ ↦ Or.inr rfl,
              fun _ ↦ ⟨coeWithScottJohnstone x₀, hx₀, (le_top : coeScottToWithTop x₀ ≤ ⊤)⟩⟩
          · rw [SetLike.mem_coe, mem_upperClosure, mem_union, mem_image, mem_singleton_iff]
            simp only [coeWithScottJohnstone_injective.eq_iff, exists_eq_right]
            refine ⟨?_, ?_⟩
            · rintro ⟨w, hwG, hwy⟩
              rcases hGsub hwG with rfl | ⟨x, hxMax, rfl⟩
              · have hwy' : (⊤ : WithTop JohnstoneDcpo) ≤ coeScottToWithTop y := hwy
                exact False.elim (WithTop.coe_ne_top (top_unique hwy'))
              · have hxy : x ≤ ofScott y := WithTop.coe_le_coe.mp hwy
                have heq : y = toScott x := WithScott.ofScott_inj.mp
                  (le_antisymm ((mem_johnstoneMax_iff_isMax.mp hxMax) hxy) hxy)
                exact Or.inl (heq ▸ hwG)
            · rintro (hyG₀ | hbad)
              · exact ⟨coeWithScottJohnstone y, hyG₀, le_rfl⟩
              · exact False.elim (WithTop.coe_ne_top (WithScott.toScott_inj.mp hbad))
        rw [hKeq]
        exact (hG₀mem.2.isCompact.image hemb.continuous).union isCompact_singleton
    · exact upperClosure_finset_mem_nonemptyCompactSaturateds_withScott hFne

/-- The Scott space $\Sigma \mathbb{J}_\top$ is not well-filtered, witnessed by the filtered family
$\mathcal{K} = \{\uparrow_{\mathbb{J}_\top}(\mathbb{J}_{\max} \setminus F) :
F \in (\mathbb{J}_{\max})^{(<\omega)}\}$ with intersection $\{\top\}$. -/
theorem not_isWellFilteredSpace_withScott_withTop_johnstoneDcpo :
    ¬ IsWellFilteredSpace (WithScott (WithTop JohnstoneDcpo)) := by
  intro hWF
  let G_of (F : Finset JohnstoneDcpo) : Set (WithScott (WithTop JohnstoneDcpo)) :=
    (fun x : JohnstoneDcpo ↦ toScott (x : WithTop JohnstoneDcpo)) ''
      (johnstoneMax \ (F : Set JohnstoneDcpo))
  let K_of (F : Finset JohnstoneDcpo) : Set (WithScott (WithTop JohnstoneDcpo)) :=
    (upperClosure (G_of F) : Set (WithScott (WithTop JohnstoneDcpo)))
  let idxSet : Set (Finset JohnstoneDcpo) :=
    {F : Finset JohnstoneDcpo | F.Nonempty ∧ (F : Set JohnstoneDcpo) ⊆ johnstoneMax}
  let 𝒦 : Set (Set (WithScott (WithTop JohnstoneDcpo))) := K_of '' idxSet
  have hdiff_ne : ∀ F : Finset JohnstoneDcpo, (johnstoneMax \ (F : Set JohnstoneDcpo)).Nonempty :=
    fun F ↦ (infinite_johnstoneMax.sdiff F.finite_toSet).nonempty
  have hF₁_mem : ({(⟨1, ⊤⟩ : JohnstoneDcpo)} : Finset JohnstoneDcpo) ∈ idxSet :=
    ⟨Finset.singleton_nonempty _, by simp [johnstoneMax]⟩
  have h𝒦filt : IsFilteredFamily 𝒦 := by
    refine ⟨⟨K_of {⟨1, ⊤⟩}, {⟨1, ⊤⟩}, hF₁_mem, rfl⟩, ?_⟩
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩; classical
    have hU : F₁ ∪ F₂ ∈ idxSet := ⟨hF₁.1.mono Finset.subset_union_left, by
      rw [Finset.coe_union]; exact union_subset hF₁.2 hF₂.2⟩
    refine ⟨K_of (F₁ ∪ F₂), ⟨F₁ ∪ F₂, hU, rfl⟩, ?_, ?_⟩
    · refine upperClosure_min (subset_trans ?_ subset_upperClosure) (upperClosure (G_of F₁)).upper
      exact image_mono (Set.sdiff_subset_sdiff_right
        (by rw [Finset.coe_union]; exact subset_union_left))
    · refine upperClosure_min (subset_trans ?_ subset_upperClosure) (upperClosure (G_of F₂)).upper
      exact image_mono (Set.sdiff_subset_sdiff_right
        (by rw [Finset.coe_union]; exact subset_union_right))
  have h𝒦cs : ∀ K ∈ 𝒦, IsCompactSaturated K := by
    rintro _ ⟨F, _, rfl⟩
    have hmem : K_of F ∈ nonemptyCompactSaturateds (WithScott (WithTop JohnstoneDcpo)) := by
      rw [nonemptyCompactSaturateds_withScott_withTop_johnstoneDcpo]
      exact Or.inl ⟨G_of F, (hdiff_ne F).image _,
        fun _ ⟨x, ⟨hxMax, _⟩, h⟩ ↦ Or.inr ⟨x, hxMax, h.symm⟩, rfl⟩
    exact hmem.2
  have hsInter : ⋂₀ 𝒦 ⊆ ({toScott (⊤ : WithTop JohnstoneDcpo)} : Set _) := fun z hz ↦ by
    rcases withTop_withScott_cases z with rfl | ⟨y, rfl⟩
    · exact rfl
    · exfalso
      obtain ⟨_, ⟨x, ⟨hxMax, _⟩, rfl⟩, hxz⟩ :=
        mem_upperClosure.mp (hz (K_of {⟨1, ⊤⟩}) ⟨{⟨1, ⊤⟩}, hF₁_mem, rfl⟩)
      have hxy : x ≤ ofScott y := WithTop.coe_le_coe.mp hxz
      have hyMax : ofScott y ∈ johnstoneMax :=
        (le_antisymm ((mem_johnstoneMax_iff_isMax.mp hxMax) hxy) hxy) ▸ hxMax
      have hFy_mem : ({ofScott y} : Finset JohnstoneDcpo) ∈ idxSet :=
        ⟨Finset.singleton_nonempty _, by simpa using hyMax⟩
      obtain ⟨_, ⟨x', ⟨hx'Max, hx'ny⟩, rfl⟩, hx'z⟩ :=
        mem_upperClosure.mp (hz (K_of {ofScott y}) ⟨{ofScott y}, hFy_mem, rfl⟩)
      have hx'y : x' ≤ ofScott y := WithTop.coe_le_coe.mp hx'z
      exact hx'ny (Finset.mem_coe.mpr (Finset.mem_singleton.mpr
        (le_antisymm hx'y ((mem_johnstoneMax_iff_isMax.mp hx'Max) hx'y))))
  obtain ⟨_, ⟨F, _, rfl⟩, hKF_sub⟩ :=
    hWF.exists_subset_of_sInter_subset h𝒦filt h𝒦cs isOpen_singleton_top_withScott hsInter
  obtain ⟨x, hx⟩ := hdiff_ne F
  exact WithTop.coe_ne_top (WithScott.toScott_inj.mp
    (mem_singleton_iff.mp (hKF_sub (subset_upperClosure ⟨x, hx, rfl⟩))))

/-! ### 4. The Coarsened Topology $\tau = \sigma(\mathbb{J}_\top) \setminus \{\{\top\}\}$ -/

/-- The topology $\tau = \{\emptyset\} \cup \{U \cup \{\top\} : U \in \sigma(\mathbb{J}) \setminus
\{\emptyset\}\}$ on `WithTop JohnstoneDcpo` ($\mathbb{J}_\top$). -/
@[instance_reducible]
def johnstoneTopTopology : TopologicalSpace (WithTop JohnstoneDcpo) where
  IsOpen W := W = ∅ ∨ ∃ U : Set (WithScott JohnstoneDcpo), IsOpen U ∧ U.Nonempty ∧
    W = (fun x : WithScott JohnstoneDcpo ↦
      ((ofScott x : JohnstoneDcpo) : WithTop JohnstoneDcpo)) '' U ∪ {⊤}
  isOpen_univ := by
    refine Or.inr ⟨Set.univ, isOpen_univ, univ_nonempty, Subset.antisymm (fun z _ ↦ ?_)
      (subset_univ _)⟩
    rcases eq_or_ne z ⊤ with rfl | hzne
    · exact Or.inr rfl
    · obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.mp hzne
      exact Or.inl ⟨toScott x, trivial, rfl⟩
  isOpen_inter := by
    rintro W₁ W₂ (rfl | ⟨U₁, hU₁, hne₁, rfl⟩) (rfl | ⟨U₂, hU₂, hne₂, rfl⟩)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (inter_empty _)
    · obtain ⟨m₁, hm₁⟩ := exists_tail_johnstoneMax_subset_of_isOpen hU₁ hne₁
      obtain ⟨m₂, hm₂⟩ := exists_tail_johnstoneMax_subset_of_isOpen hU₂ hne₂
      refine Or.inr ⟨U₁ ∩ U₂, hU₁.inter hU₂,
        ⟨jPt (max m₁ m₂) ⊤, hm₁ _ (le_max_left _ _), hm₂ _ (le_max_right _ _)⟩, ?_⟩
      change (coeScottToWithTop '' U₁ ∪ {⊤}) ∩ (coeScottToWithTop '' U₂ ∪ {⊤}) =
        coeScottToWithTop '' (U₁ ∩ U₂) ∪ {⊤}
      rw [image_inter coeScottToWithTop_injective]
      ext z; simp only [mem_inter_iff, mem_union, mem_singleton_iff]; tauto
  isOpen_sUnion := by
    intro S hS
    by_cases hall : ∀ W ∈ S, W = ∅
    · exact Or.inl (sUnion_eq_empty.mpr hall)
    · push Not at hall
      obtain ⟨W₀, hW₀S, hW₀ne⟩ := hall
      let U_tot : Set (WithScott JohnstoneDcpo) := ⋃ W ∈ S, coeScottToWithTop ⁻¹' W
      have hUtot_open : IsOpen U_tot := isOpen_biUnion fun W hWS ↦ by
        rcases hS W hWS with rfl | ⟨U, hUopen, _, rfl⟩
        · exact isOpen_empty
        · change IsOpen (coeScottToWithTop ⁻¹' (coeScottToWithTop '' U ∪ {⊤}))
          rwa [preimage_coeScottToWithTop_image_union_top]
      have hUtot_ne : U_tot.Nonempty := by
        rcases hS W₀ hW₀S with rfl | ⟨U₀, _, ⟨x₀, hx₀⟩, hW₀U₀⟩
        · exact False.elim (not_nonempty_empty hW₀ne)
        · refine ⟨x₀, mem_iUnion₂.mpr ⟨W₀, hW₀S, ?_⟩⟩
          rw [hW₀U₀]; exact (preimage_coeScottToWithTop_image_union_top U₀).symm ▸ hx₀
      refine Or.inr ⟨U_tot, hUtot_open, hUtot_ne, Subset.antisymm ?_ ?_⟩
      · rintro z ⟨W, hWS, hzW⟩
        rcases hS W hWS with rfl | ⟨U, _, _, rfl⟩
        · exact False.elim hzW
        · rcases hzW with ⟨x, hxU, rfl⟩ | rfl
          · exact Or.inl ⟨x, mem_iUnion₂.mpr ⟨_, hWS,
              (preimage_coeScottToWithTop_image_union_top U).symm ▸ hxU⟩, rfl⟩
          · exact Or.inr rfl
      · rintro z (⟨x, hxUtot, rfl⟩ | rfl)
        · obtain ⟨W, hWS, hxW⟩ := mem_iUnion₂.mp hxUtot; exact ⟨W, hWS, hxW⟩
        · rcases hS W₀ hW₀S with rfl | ⟨U₀, _, _, rfl⟩
          · exact False.elim (not_nonempty_empty hW₀ne)
          · exact ⟨_, hW₀S, Or.inr rfl⟩

/-- Explicit defining formula for `@IsOpen (WithTop JohnstoneDcpo) johnstoneTopTopology`. -/
theorem isOpen_johnstoneTopTopology_def (W : Set (WithTop JohnstoneDcpo)) :
    @IsOpen (WithTop JohnstoneDcpo) johnstoneTopTopology W ↔
      W = ∅ ∨ ∃ U : Set (WithScott JohnstoneDcpo), IsOpen U ∧ U.Nonempty ∧
        W = (fun x : WithScott JohnstoneDcpo ↦
          ((ofScott x : JohnstoneDcpo) : WithTop JohnstoneDcpo)) '' U ∪ {⊤} := Iff.rfl

/-- Identification $\tau = \sigma(\mathbb{J}_\top) \setminus \{\{\top\}\}$. -/
theorem isOpen_johnstoneTopTopology_iff {W : Set (WithTop JohnstoneDcpo)} :
    @IsOpen (WithTop JohnstoneDcpo) johnstoneTopTopology W ↔
      @IsOpen (WithTop JohnstoneDcpo) (Topology.scott (WithTop JohnstoneDcpo) Set.univ) W ∧
        W ≠ {⊤} := by
  rw [isOpen_johnstoneTopTopology_def, isOpen_scott_withTop_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨U, hUopen, ⟨x, hxU⟩, rfl⟩)
    · exact ⟨Or.inl rfl, Set.empty_ne_singleton ⊤⟩
    · refine ⟨Or.inr (Or.inr ⟨U, hUopen, ⟨x, hxU⟩, rfl⟩), fun hbad ↦ ?_⟩
      exact WithTop.coe_ne_top (hbad ▸ Or.inl ⟨x, hxU, rfl⟩ : coeScottToWithTop x ∈ ({⊤} : Set _))
  · rintro ⟨(rfl | rfl | h), hne⟩
    · exact Or.inl rfl
    · exact False.elim (hne rfl)
    · exact Or.inr h

/-- Characterization of closed subsets of `johnstoneTopTopology`. -/
theorem isClosed_johnstoneTopTopology_iff {F : Set (WithTop JohnstoneDcpo)} :
    @IsClosed (WithTop JohnstoneDcpo) johnstoneTopTopology F ↔
      @IsClosed (WithTop JohnstoneDcpo) (Topology.scott (WithTop JohnstoneDcpo) Set.univ) F ∧
        F ≠ ({⊤} : Set (WithTop JohnstoneDcpo))ᶜ := by
  let tTau : TopologicalSpace (WithTop JohnstoneDcpo) := johnstoneTopTopology
  let tS : TopologicalSpace (WithTop JohnstoneDcpo) :=
    Topology.scott (WithTop JohnstoneDcpo) Set.univ
  rw [← @isOpen_compl_iff _ F tTau, isOpen_johnstoneTopTopology_iff, @isOpen_compl_iff _ F tS]
  exact and_congr_right fun _ ↦
    ⟨fun h heq ↦ h (by rw [heq, compl_compl]), fun h heq ↦ h (by rw [← heq, compl_compl])⟩

private lemma isClosed_Iic_johnstoneTopTopology (x : WithTop JohnstoneDcpo) :
    @IsClosed (WithTop JohnstoneDcpo) johnstoneTopTopology (Set.Iic x) := by
  rw [isClosed_johnstoneTopTopology_iff]
  refine ⟨?_, fun hbad ↦ ?_⟩
  · let tS : TopologicalSpace (WithTop JohnstoneDcpo) :=
      Topology.scott (WithTop JohnstoneDcpo) Set.univ
    have _ : @Topology.IsScott (WithTop JohnstoneDcpo) Set.univ _ tS := ⟨rfl⟩
    exact @isClosed_Iic (WithTop JohnstoneDcpo) tS _ _ x
  · rcases eq_or_ne x ⊤ with rfl | hxne
    · exact (hbad ▸ mem_Iic.mpr le_rfl : (⊤ : WithTop JohnstoneDcpo) ∈ ({⊤} : Set _)ᶜ) rfl
    · obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp hxne
      have hn : ((⟨y.fst + 1, ⊤⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo) ∈
          Set.Iic (y : WithTop _) := hbad.symm ▸ WithTop.coe_ne_top
      have heq := johnstone_eq_of_snd_eq_top_of_le rfl (WithTop.coe_le_coe.mp hn)
      exact (PNat.lt_add_one_iff.mpr le_rfl).ne' (congrArg JohnstoneDcpo.fst heq)

/-- Point closures in `johnstoneTopTopology` agree with principal lower sets:
$\overline{\{x\}}_\tau = \downarrow_{\mathbb{J}_\top} x$. -/
theorem closure_singleton_johnstoneTopTopology (x : WithTop JohnstoneDcpo) :
    @closure (WithTop JohnstoneDcpo) johnstoneTopTopology {x} = Set.Iic x := by
  let _ : TopologicalSpace (WithTop JohnstoneDcpo) := johnstoneTopTopology
  refine Subset.antisymm
    (closure_minimal (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))
      (isClosed_Iic_johnstoneTopTopology x)) fun y hyx ↦ mem_closure_iff.mpr fun W hW hyW ↦ ?_
  have hW' : IsOpen (ofScott ⁻¹' W) := (isOpen_johnstoneTopTopology_iff.mp hW).1
  exact ⟨x, Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hW'
    (hyx : toScott y ≤ toScott x) hyW, rfl⟩

/-- Order compatibility of `johnstoneTopTopology`: $x \in \overline{\{y\}}_\tau \iff x \le y$. -/
theorem mem_closure_singleton_johnstoneTopTopology_iff {x y : WithTop JohnstoneDcpo} :
    x ∈ @closure (WithTop JohnstoneDcpo) johnstoneTopTopology {y} ↔ x ≤ y := by
  rw [closure_singleton_johnstoneTopTopology, mem_Iic]

/-- `(WithTop JohnstoneDcpo, johnstoneTopTopology)` is a $T_0$ topological space. -/
theorem t0Space_johnstoneTopTopology :
    @T0Space (WithTop JohnstoneDcpo) johnstoneTopTopology := by
  let _ : TopologicalSpace (WithTop JohnstoneDcpo) := johnstoneTopTopology
  refine (t0Space_iff_inseparable (WithTop JohnstoneDcpo)).mpr fun x y hxy ↦ Iic_injective ?_
  rw [← closure_singleton_johnstoneTopTopology x, ← closure_singleton_johnstoneTopTopology y]
  exact inseparable_iff_closure_eq.mp hxy

/-- Strict topology inequality corresponding to $\tau \subsetneqq \sigma(\mathbb{J}_\top)$: the
Scott topology on `WithTop JohnstoneDcpo` is strictly finer than `johnstoneTopTopology`. -/
theorem scott_lt_johnstoneTopTopology :
    Topology.scott (WithTop JohnstoneDcpo) Set.univ < johnstoneTopTopology :=
  lt_of_le_not_ge (fun _ hW ↦ (isOpen_johnstoneTopTopology_iff.mp hW).1) fun hle ↦
    (isOpen_johnstoneTopTopology_iff.mp (hle {⊤} isOpen_singleton_top_scott)).2 rfl

/-- The finite-height first column $\{(1, n) : n \in \mathbb{N}^+\}$ embedded in
`Topology.WithScott (WithTop JohnstoneDcpo)`. -/
def johnstoneColumnOne : Set (WithScott (WithTop JohnstoneDcpo)) :=
  {z | ∃ n : ℕ+, z = toScott ((⟨1, (n : WithTop ℕ+)⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo)}

/-- The finite-height first column $\{(1, n) : n \in \mathbb{N}^+\}$ is not Scott-closed in
`WithTop JohnstoneDcpo`, because its directed supremum $(1, \infty)$ lies outside it. -/
theorem not_isClosed_columnOne_withScott : ¬ IsClosed johnstoneColumnOne := by
  intro hcl
  have hdsc : DirSupClosed johnstoneColumnOne := Topology.IsScott.dirSupClosed_of_isClosed hcl
  have hne : johnstoneColumnOne.Nonempty :=
    ⟨toScott ((⟨1, ((1 : ℕ+) : WithTop ℕ+)⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo), 1, rfl⟩
  have hdir : DirectedOn (· ≤ ·) johnstoneColumnOne := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨toScott ((⟨1, ((max n₁ n₂ : ℕ+) : WithTop ℕ+)⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo),
      ⟨max n₁ n₂, rfl⟩,
      WithTop.coe_le_coe.mpr (Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left n₁ n₂)⟩),
      WithTop.coe_le_coe.mpr (Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right n₁ n₂)⟩)⟩
  have hlub : IsLUB johnstoneColumnOne (coeWithScottJohnstone (jPt 1 ⊤)) := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact WithTop.coe_le_coe.mpr (Or.inl ⟨rfl, le_top⟩),
      fun b hb ↦ ?_⟩
    rcases withTop_withScott_cases b with rfl | ⟨u, rfl⟩
    · exact (le_top : coeScottToWithTop (jPt 1 ⊤) ≤ ⊤)
    · refine WithTop.coe_le_coe.mpr ((isLUB_column_johnstoneDcpo 1).2 ?_)
      rintro _ ⟨n, rfl⟩; exact WithTop.coe_le_coe.mp (hb ⟨n, rfl⟩)
  obtain ⟨n, hn⟩ := hdsc Subset.rfl hne hdir hlub
  exact WithTop.coe_ne_top (congrArg JohnstoneDcpo.snd
    (WithTop.coe_injective (WithScott.toScott_inj.mp hn))).symm

/-- Strict topology inequality corresponding to $\upsilon(\mathbb{J}_\top) \subsetneqq \tau$:
`johnstoneTopTopology` is strictly finer than `Topology.upper (WithTop JohnstoneDcpo)`. -/
theorem johnstoneTopTopology_lt_upper :
    johnstoneTopTopology < Topology.upper (WithTop JohnstoneDcpo) := by
  refine lt_of_le_not_ge ?_ ?_
  · rw [Topology.upper, le_generateFrom_iff_subset_isOpen]
    rintro W ⟨x, rfl⟩
    let _ : TopologicalSpace (WithTop JohnstoneDcpo) := johnstoneTopTopology
    exact (isClosed_Iic_johnstoneTopTopology x).isOpen_compl
  · intro hle
    let C₀ : Set (WithScott JohnstoneDcpo) :=
      {x | ∃ k : ℕ+, (ofScott x).snd = (k : WithTop ℕ+) ∧ k ≤ (ofScott x).fst}
    have hC₀cl : IsClosed C₀ := by
      refine isClosed_of_isLowerSet_of_exists_notMem (fun y z hzy ⟨k, hky, hkle⟩ ↦ ?_) fun j ↦ ?_
      · obtain ⟨hzfst, hzsnd⟩ := JohnstoneDcpo.eq_fst_and_snd_le_of_le_of_snd_ne_top hzy
          (hky ▸ WithTop.coe_ne_top)
        have hzsnd' : (ofScott z).snd ≤ (k : WithTop ℕ+) := hky ▸ hzsnd
        rcases johnstone_withScott_cases z with ⟨_, htop⟩ | ⟨r, _, hr⟩
        · exact False.elim (WithTop.coe_ne_top (top_unique (htop ▸ hzsnd')))
        · exact ⟨r, hr, (WithTop.coe_le_coe.mp (hr ▸ hzsnd')).trans (hzfst ▸ hkle)⟩
      · refine ⟨j + 1, fun ⟨k, hk, hkle⟩ ↦ ?_⟩
        have hkeq : j + 1 = k :=
          WithTop.coe_injective (hk : ((j + 1 : ℕ+) : WithTop ℕ+) = (k : WithTop ℕ+))
        exact (PNat.lt_add_one_iff.mpr le_rfl).not_ge (hkeq.symm ▸ hkle)
    let C : Set (WithTop JohnstoneDcpo) := coeScottToWithTop '' C₀
    have hC_tau_cl : @IsClosed (WithTop JohnstoneDcpo) johnstoneTopTopology C := by
      rw [isClosed_johnstoneTopTopology_iff]
      refine ⟨?_, fun hbad ↦ ?_⟩
      · have hcl' := isClosedEmbedding_coe_withScott_johnstoneDcpo.isClosedMap C₀ hC₀cl
        have heq_pre : toScott ⁻¹' (coeWithScottJohnstone '' C₀) = C := by
          ext z; simp [coeWithScottJohnstone, C]
        exact heq_pre ▸ hcl'
      · have hmem : ((⟨1, (2 : ℕ+)⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo) ∈ C :=
          hbad.symm ▸ WithTop.coe_ne_top
        obtain ⟨x, ⟨k, hkx, hkle⟩, hxeq⟩ := hmem
        have hx12 : ofScott x = ⟨1, (2 : ℕ+)⟩ := WithTop.coe_injective hxeq
        rw [hx12] at hkx hkle
        exact (by decide : ¬ ((2 : ℕ+) ≤ 1)) ((WithTop.coe_injective hkx : (2 : ℕ+) = k) ▸ hkle)
    have hCc_tau : @IsOpen (WithTop JohnstoneDcpo) johnstoneTopTopology Cᶜ := by
      let _ : TopologicalSpace (WithTop JohnstoneDcpo) := johnstoneTopTopology
      exact hC_tau_cl.isOpen_compl
    have hCc_withUpper : IsOpen (WithUpper.ofUpper ⁻¹' Cᶜ) := hle Cᶜ hCc_tau
    let p : WithUpper (WithTop JohnstoneDcpo) :=
      WithUpper.toUpper ((⟨1, ⊤⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo)
    have hp_mem : p ∈ WithUpper.ofUpper ⁻¹' Cᶜ := by
      rintro ⟨x, ⟨k, hkx, _⟩, hxeq⟩
      have hx1 : ofScott x = ⟨1, ⊤⟩ := WithTop.coe_injective hxeq
      rw [hx1] at hkx; exact WithTop.coe_ne_top hkx.symm
    obtain ⟨B, ⟨t, htfin, rfl⟩, hpB, hBsub⟩ :=
      Topology.IsUpper.isTopologicalBasis.isOpen_iff.mp hCc_withUpper p hp_mem
    have htnottop : WithUpper.toUpper (⊤ : WithTop JohnstoneDcpo) ∉ t := fun ht_top ↦
      hpB ⟨WithUpper.toUpper ⊤, ht_top, WithUpper.toUpper_le_toUpper.mpr le_top⟩
    let g : JohnstoneDcpo → WithUpper (WithTop JohnstoneDcpo) :=
      fun y ↦ WithUpper.toUpper (y : WithTop JohnstoneDcpo)
    have ht₀fin : (g ⁻¹' t).Finite :=
      htfin.preimage (WithUpper.toUpper.injective.comp WithTop.coe_injective).injOn
    classical
    let F : Finset JohnstoneDcpo := ht₀fin.toFinset
    let M : ℕ+ := ⟨F.sup (fun y : JohnstoneDcpo ↦ (y.fst : ℕ)) + 1, Nat.succ_pos _⟩
    let q : WithUpper (WithTop JohnstoneDcpo) :=
      WithUpper.toUpper ((⟨M, (M : WithTop ℕ+)⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo)
    have hq_low : q ∈ (lowerClosure t : Set (WithUpper (WithTop JohnstoneDcpo))) :=
      by_contra fun hqnot ↦ (hBsub hqnot) ⟨jPt M M, ⟨M, rfl, le_rfl⟩, rfl⟩
    obtain ⟨w, hwt, hqw⟩ := mem_lowerClosure.mp hq_low
    have hwne : WithUpper.ofUpper w ≠ ⊤ := fun htop ↦
      htnottop ((WithUpper.ofUpper_inj.mp htop : w = WithUpper.toUpper ⊤) ▸ hwt)
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hwne
    have hyF : y ∈ F := ht₀fin.mem_toFinset.mpr
      (show g y ∈ t from (WithUpper.ofUpper_inj.mp hy : g y = w) ▸ hwt)
    have hMy : (⟨M, (M : WithTop ℕ+)⟩ : JohnstoneDcpo) ≤ y := by
      have hqw' : ((⟨M, (M : WithTop ℕ+)⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo) ≤
          WithUpper.ofUpper w := WithUpper.ofUpper_le_ofUpper.mpr hqw
      rw [← hy] at hqw'; exact WithTop.coe_le_coe.mp hqw'
    have hltM : (y.fst : ℕ) < (M : ℕ) :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun z : JohnstoneDcpo ↦ (z.fst : ℕ)) hyF)
    rcases JohnstoneDcpo.le_iff.mp hMy with ⟨hfst, _⟩ | ⟨_, hsnd⟩
    · exact hltM.ne' (congrArg PNat.val hfst)
    · have hsnd' : (M : WithTop ℕ+) ≤ (y.fst : WithTop ℕ+) := hsnd
      have hMle : M ≤ y.fst := WithTop.coe_le_coe.mp hsnd'
      exact hltM.not_ge hMle

/-- In $(\mathbb{J}_\top, \tau)$, the irreducible closed subsets are precisely the principal lower
sets $\downarrow_{\mathbb{J}_\top} x = \overline{\{x\}}_\tau$ ($x \in \mathbb{J}_\top$). -/
theorem irreducibleCloseds_johnstoneTopTopology :
    @irreducibleCloseds (WithTop JohnstoneDcpo) johnstoneTopTopology =
      Set.range fun x : WithTop JohnstoneDcpo ↦ Set.Iic x := by
  let _ : TopologicalSpace (WithTop JohnstoneDcpo) := johnstoneTopTopology
  ext F; simp only [mem_irreducibleCloseds_iff, mem_range]
  constructor
  · rintro ⟨hFcl, hFirr⟩
    obtain ⟨hFscott, hFne_compl⟩ := isClosed_johnstoneTopTopology_iff.mp hFcl
    let F' : Set (WithScott (WithTop JohnstoneDcpo)) := ofScott ⁻¹' F
    have hF'cl : IsClosed F' := hFscott
    have hFlow : IsLowerSet F' := Topology.IsScott.isLowerSet_of_isClosed hF'cl
    by_cases htop : (⊤ : WithTop JohnstoneDcpo) ∈ F
    · exact ⟨⊤, Subset.antisymm (fun x _ ↦ hFlow (le_top : x ≤ (⊤ : WithTop _)) htop)
        fun x _ ↦ mem_Iic.mpr (le_top : x ≤ ⊤)⟩
    · have hFsub : F ⊆ ({⊤} : Set (WithTop JohnstoneDcpo))ᶜ :=
        fun z hzF hztop ↦ htop (mem_singleton_iff.mp hztop ▸ hzF)
      have hF'irr : IsIrreducible F' := by
        refine ⟨hFirr.nonempty, isPreirreducible_iff_isClosed_union_isClosed.mpr
          fun G₁ G₂ hG₁ hG₂ hcov ↦ ?_⟩
        let H₁ : Set (WithTop JohnstoneDcpo) := toScott ⁻¹' G₁
        let H₂ : Set (WithTop JohnstoneDcpo) := toScott ⁻¹' G₂
        by_cases hH₁ : H₁ = ({⊤} : Set (WithTop JohnstoneDcpo))ᶜ
        · exact Or.inl (show F ⊆ H₁ from hH₁ ▸ hFsub)
        · by_cases hH₂ : H₂ = ({⊤} : Set (WithTop JohnstoneDcpo))ᶜ
          · exact Or.inr (show F ⊆ H₂ from hH₂ ▸ hFsub)
          · exact isPreirreducible_iff_isClosed_union_isClosed.mp hFirr.isPreirreducible H₁ H₂
              (isClosed_johnstoneTopTopology_iff.mpr ⟨hG₁, hH₁⟩)
              (isClosed_johnstoneTopTopology_iff.mpr ⟨hG₂, hH₂⟩) hcov
      have hF'mem : F' ∈ irreducibleCloseds (WithScott (WithTop JohnstoneDcpo)) := ⟨hF'cl, hF'irr⟩
      rw [irreducibleCloseds_withScott_withTop_johnstoneDcpo] at hF'mem
      rcases hF'mem with ⟨x, hFx⟩ | hFrange
      · exact ⟨ofScott x, Set.ext fun z ↦ Set.ext_iff.mp hFx (toScott z)⟩
      · exfalso; apply hFne_compl
        ext z
        have hziff := Set.ext_iff.mp hFrange (toScott z)
        change z ∈ F ↔ z ≠ ⊤
        rw [show (z ∈ F) ↔ toScott z ∈ F' from Iff.rfl, hziff]
        simp only [mem_range, WithScott.toScott_inj]
        exact ⟨fun ⟨_, hy⟩ htopz ↦ WithTop.coe_ne_top (hy.trans htopz),
          WithTop.ne_top_iff_exists.mp⟩
  · rintro ⟨x, rfl⟩
    rw [← closure_singleton_johnstoneTopTopology x]
    exact @closure_singleton_mem_irreducibleCloseds (WithTop JohnstoneDcpo) johnstoneTopTopology x

/-- The space $(\mathbb{J}_\top, \tau)$ is quasi-sober (and hence sober, since it is $T_0$). -/
theorem quasiSober_johnstoneTopTopology :
    @QuasiSober (WithTop JohnstoneDcpo) johnstoneTopTopology := by
  let _ : TopologicalSpace (WithTop JohnstoneDcpo) := johnstoneTopTopology
  refine ⟨fun {F} hFirr hFcl ↦ ?_⟩
  have hFmem : F ∈ @irreducibleCloseds (WithTop JohnstoneDcpo) johnstoneTopTopology := ⟨hFcl, hFirr⟩
  rw [irreducibleCloseds_johnstoneTopTopology] at hFmem
  obtain ⟨x, rfl⟩ := hFmem
  exact ⟨x, closure_singleton_johnstoneTopTopology x⟩

/-- The space $(\mathbb{J}_\top, \tau)$ is well-filtered. -/
theorem isWellFilteredSpace_johnstoneTopTopology :
    @IsWellFilteredSpace (WithTop JohnstoneDcpo) johnstoneTopTopology :=
  @IsWellFilteredSpace.of_quasiSober
    (WithTop JohnstoneDcpo) johnstoneTopTopology quasiSober_johnstoneTopTopology

/-- The space $(\mathbb{J}_\top, \tau)$ is a $d$-space. -/
theorem isDSpace_johnstoneTopTopology :
    @IsDSpace (WithTop JohnstoneDcpo) johnstoneTopTopology :=
  @IsDSpace.of_isWellFilteredSpace
    (WithTop JohnstoneDcpo) johnstoneTopTopology isWellFilteredSpace_johnstoneTopTopology

/-! ### 5. Affirmative Answer to Question C -/

private def withScottHomeomorphOfOrderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    WithScott P ≃ₜ WithScott Q :=
  let e' : WithScott P ≃o WithScott Q :=
    { toEquiv := ofScott.trans (e.toEquiv.trans toScott), map_rel_iff' := e.map_rel_iff' }
  { toEquiv := e'.toEquiv
    continuous_toFun := (Topology.IsScott.scottContinuousOn_iff_continuous (D := Set.univ)
      (fun _ _ _ ↦ trivial)).mp fun _ _ _ _ _ ha ↦ e'.isLUB_image.mpr (by simpa using ha)
    continuous_invFun := (Topology.IsScott.scottContinuousOn_iff_continuous (D := Set.univ)
      (fun _ _ _ ↦ trivial)).mp fun _ _ _ _ _ ha ↦ e'.symm.isLUB_image.mpr (by simpa using ha) }

private lemma isWellFilteredSpace_of_homeomorph {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (h : X ≃ₜ Z) [IsWellFilteredSpace Z] : IsWellFilteredSpace X := by
  refine ⟨fun ℱ hℱ hK U hU hsub ↦ ?_⟩
  have hK' : ∀ K' ∈ (fun K ↦ h '' K) '' ℱ, IsCompactSaturated K' := by
    rintro _ ⟨K, hKmem, rfl⟩; exact h.isCompactSaturated_image.mpr (hK K hKmem)
  have hsub' : ⋂₀ ((fun K ↦ h '' K) '' ℱ) ⊆ h '' U := fun z hz ↦ by
    refine ⟨h.symm z, hsub fun K hKmem ↦ ?_, h.apply_symm_apply z⟩
    obtain ⟨w, hwK, rfl⟩ := hz (h '' K) ⟨K, hKmem, rfl⟩; simpa using hwK
  obtain ⟨_, ⟨K, hKmem, rfl⟩, hKU⟩ := IsWellFilteredSpace.exists_subset_of_sInter_subset
    (hℱ.image h) hK' (h.isOpenMap U hU) hsub'
  exact ⟨K, hKmem, (image_subset_image_iff h.injective).mp hKU⟩

/-- **Well-filtered $T_0$ space with non-well-filtered Scott space**: there exists a $T_0$,
quasi-sober, and well-filtered topological space $Y$ whose specialization poset $\Omega Y$ equipped
with the Scott topology $\Sigma \Omega Y$ is not well-filtered. -/
theorem exists_wellFiltered_not_wellFiltered_scott :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      @T0Space Y tY ∧
      @QuasiSober Y tY ∧
      @IsWellFilteredSpace Y tY ∧
      ¬ IsWellFilteredSpace (WithScott (Specialization Y)) := by
  refine ⟨WithTop JohnstoneDcpo, johnstoneTopTopology, t0Space_johnstoneTopTopology,
    quasiSober_johnstoneTopTopology, isWellFilteredSpace_johnstoneTopTopology, ?_⟩
  let _ : TopologicalSpace (WithTop JohnstoneDcpo) := johnstoneTopTopology
  intro hWF
  let specOrderIso : WithTop JohnstoneDcpo ≃o Specialization (WithTop JohnstoneDcpo) :=
    { toEquiv := Specialization.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        rw [Specialization.toEquiv_le_toEquiv, specializes_iff_mem_closure,
          mem_closure_singleton_johnstoneTopTopology_iff] }
  have hWF' : IsWellFilteredSpace (WithScott (WithTop JohnstoneDcpo)) :=
    @isWellFilteredSpace_of_homeomorph _ _ _ _ (withScottHomeomorphOfOrderIso specOrderIso) hWF
  exact not_isWellFilteredSpace_withScott_withTop_johnstoneDcpo hWF'

/-- **Order-compatible sober dcpo topology with non-well-filtered Scott topology**: there exists a
directed-complete poset $P$ and an order-compatible $T_0$ topology $\tau$ on $P$ with
$\upsilon(P) \subseteq \tau \subseteq \sigma(P)$ such that $(P, \tau)$ is quasi-sober and
well-filtered while $\Sigma P$ is not well-filtered. -/
theorem exists_dcpo_topology_wellFiltered_scott_not_wellFiltered :
    ∃ (P : Type) (_ : PartialOrder P) (τ : TopologicalSpace P),
      Order.IsDirectedComplete P ∧
      @T0Space P τ ∧
      Topology.scott P Set.univ ≤ τ ∧
      τ ≤ Topology.upper P ∧
      (∀ x y : P, x ∈ @closure P τ {y} ↔ x ≤ y) ∧
      @QuasiSober P τ ∧
      @IsWellFilteredSpace P τ ∧
      ¬ IsWellFilteredSpace (WithScott P) :=
  ⟨WithTop JohnstoneDcpo, inferInstance, johnstoneTopTopology, inferInstance,
    t0Space_johnstoneTopTopology, scott_lt_johnstoneTopTopology.le,
    johnstoneTopTopology_lt_upper.le,
    fun _ _ ↦ mem_closure_singleton_johnstoneTopTopology_iff,
    quasiSober_johnstoneTopTopology, isWellFilteredSpace_johnstoneTopTopology,
    not_isWellFilteredSpace_withScott_withTop_johnstoneDcpo⟩

end Papers.arxiv_2607_06308
